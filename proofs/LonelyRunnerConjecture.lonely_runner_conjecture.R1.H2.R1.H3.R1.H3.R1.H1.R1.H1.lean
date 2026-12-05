import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H3_R1_H3_R1_H1_R1
import Mathlib

/-!
# Eight lonely runners: the prime sieve on 37 (a1 1..18), 59 (a1 1..29), 67 (a1 1..2)

Step `LonelyRunnerConjecture.lonely_runner_conjecture.R1.H2.R1.H3.R1.H3.R1.H1.R1.H1`: for every sorted residue tuple `a` (`a 0 = 1`, `a` monotone, `a 6 ≤ p / 2`) in the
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

-- p = 37, a1 in [1, 1], 58 certified tuples
theorem c0 : mainCheck 37 1 1
    [0x18c08c00000018c08c00000018c08c09300000018c08c09300038c18c00028c08c00007105f00018608618e08e18b08b18808818208209300038c18c00028c08c00007105e00018608618e08e18b08b18808818208209300000018208219009018808800000018208219009018808800028708709218200028708719208200000f00900018e08e18908909218a08a18b08b08300028708709218200028708719208200000e00900018e08e18908909218a08a18b08b08300007f07e03f03e02f02e01701600700600008f08308208d08809108508608b08e087,
    0x18a08a18908900000018a08a18908900000018908900000018908900000018308318f08f18908900000018308318f08f18908900000019209218c08c18308318b08b00000019209218c08c18308318b08b00000018908918a08a00000018908918a08a00000018c08c18b08b18408408309300000018c08c18b08b18408408309300007707606706606306205705602702600700600009008508808308f08408708b08608d,
    0x18c08c18908909300000018c08c18908909300000018e08e18608618208209318b08b00000018e08e18608618208209318b08b00000018208218f08f00000018208218f08f00000018808800000018808800000019209208200000019209208200000018808818508508208309200000018808818508508208309200005f05e04f04e01f01e01701600f00e00700600008408308808209208a086087,
    0x18808800000018808800000018208219209208300000018208219209208300000018908900000018908900000018208219209208300000018208219209208300000018208218f08f18908918808800000018208218f08f18908918808800000008209200000008209200004f04e04704602f02e02702600f00e00700600008408b09208208a088086087,
    0x18908900000018908900000018908918c08c00000018908918c08c00000018c08c18908900000018c08c18908900000018208209200000018208209200000018708708a00000018808800000018808800000018d08d18708709318a08a18808809208200000018d08d18708709318a08a18808809208200006f06e06706604f04e04704604500f00e00700600009108509008208a08e088087086,
    0x18a08a18708718508518408418208219009000000018a08a18708718508518408418208219009000000018808800000018808800000019209208200000019209208200000018508519209200000018508519209200000018808818508508308209200000018808818508508308209200005f05e04f04e04704600f00e00700600008408a08909208308d088087086,
    0x18308309300000018308309300000018b08b00000018b08b00000018808800000018808800000008318b08b09318808808200000008318b08b09318808808200001f01e01701600f00e00700600008509208b08208808e086087,
    0x18808800000018808800000018808818508508318a08a09208200000018808818508508318a08a09208200000f00e00700600008f08508208808e086087,
    0x18408400028c08c00038c18c00005302500018a08a19209219109118408418c08c18808800028c08c00038c18c00005202500018a08a19209219109118408418c08c18808800028d08d00028d08d00038d18d00038d18d00002702601301200018c08c18508518408418308309300000018c08c00000018c08c00007807707603803703600008309008708d08908608a,
    0x18808800000018808800000018c08c00000018c08c00003703601701600009008808608b08708c08a089083,
    0x09318300019308300007c04200018708718408418308318f08f08500009318300019308300007c04300018708718408418308318f08f08500000019109118a08a18f08f18308318c08c18708700000019109118a08a18f08f18308318c08c18708700003b03a03303200009308f08308408a08808708d089,
    0x18508519109118708700000018508519109118708700000018a08a00000018a08a00000018908900000018908900000018e08e09318408408518b08b08f00000018e08e09318408408518b08b08f00007307206b06a06306200b00a00009108f08608408308908808b08d,
    0x19009000000019009000000018a08a18708718508518408418208219309300000018a08a18708718508518408418208219309300000018a08a00000018a08a00007f07e05f05e05305200009308f08c08708b08808d08a089086083,
    0x19309319109118408418b08b18e08e00000019309319109118408418b08b18e08e00005f05e00009008308208d08908b08708a,
    0x19009018708700000019009018708700006f06e00008f08708e08d08b08308a08908808c086,
    0x19109100000019109100000018b08b00000018b08b00007f07e02b02a00009208f08708d08b08c089088083,
    0x19009018708700000019009018708700000018a08a00000018a08a00000018908900000018908900000018308309308400000018308318d08d09308400000018308318d08d09308400007b07a06b06a06306200c00b00a00008408f08308608d08808c08b089,
    0x18808800000018808800000018a08a00000018a08a00000018908900000018908900000018d08d09318408408308f00000018d08d09318408408308f00006f06e06b06a06306200b00a00009108f08808e08508408a08c08908b,
    0x18208218608608309200000018208218608608309200004304200008508908c08608808a087,
    0x18808818208208518308309200000018808818208208518308309200004304200008308708808d08a089086,
    0x18608618308308508209200000018608618308308508209200004304200008308c08608a08d088,
    0x18b08b18708718808808f08400000018b08b18708718808808f08400002302200008308a08d08c089,
    0x08308608b08d08708908c,
    0x19209200000019209200000018508509200000018508509200000018b08b00000018b08b00000018708709218308318808808409100000018708709218308318808808409100007f07e07b07a02702602302200009008409308e08b08708c08308d089088,
    0x18208209200000018208209200000018f08f18c08c08418908900000018f08f18c08c08418908900004304201701600009008908c08808208a087,
    0x38d18d38a18a38718728708708c00028d08d28a08a38718728708718c00004f01900018e08e19009018508518808818f08f18908908400038d18d38a18a38718728708708c00028d08d28a08a38718728708718c00004e01900018e08e19009018508518808818f08f18908908400000018208208509200000018208208509200005705604304200009008e08a08808c087089086082,
    0x08209200000008209200004304200008308c08d08b08608e08808a087,
    0x28708718a00028708708a00006304100018b08b18a08a18d08d18808818208209208300028708718a00028708708a00006204100018b08b18a08a18d08d18808818208209208300002302200008908c08e08608808a087082,
    0x28408408300038418418300004e02800018308319309319109118508518208218d08d18708709000028408408300038418418300004f02800018308319309319109118508518208218d08d18708709000000018a08a18708718508518208218f08f00000018a08a18708718508518208218f08f00000018508519209200000018508519209200000018608608309200000018608608309200006b06a04f04e02702602302200008f08308209208d08c08908508808b08a087086,
    0x18b08b09118e08e00000018b08b09118e08e00028a08a18d08908600028a08a08d18918600006102300018a08a09118708718808809208500028a08a18d08908600028a08a08d18918600006102200018a08a09118708718808809208500004b04a04304200009208e08d08908808708a086082,
    0x18618908d18a00008608918d08a00006302100018a08a09109018708709208200018618908d18a00008608918d08a00006202100018a08a09109018708709208200004304200008308e08c08608a08d088,
    0x18408418f08f00000018408418f08f00000018808818208208509200000018808818208208509200006f06e02302200008f08808d08a089083086,
    0x18608618308308508209200000018608618308308508209200000018f08f18c08c18908909308400000018f08f18c08c18908909308400000018608608c08900002302201701601500008308c08708208a08908d088086,
    0x18408418f08f00000018408418f08f00004f04e00008f08308d08a08808c089086,
    0x08208a08d08908c087088086,
    0x18608618308308508209200000018608618308308508209200002302200008308e08c089086088,
    0x18708709018f08f18308318608609208500000018708709018f08f18308318608609208500002302200008308b08c08d086089087088,
    0x19009018708708200000019009018708708200000018808800000018808800029009000029009000003802600018808818408418608608208509200029009000029009000003802700018808818408418608608208509200007307206306201301200008f08408308908808c08b08d,
    0x28708700038718700007d00300018c08c18808819009018b08b18d08d00028708700038718700007d00200018c08c18808819009018b08b18d08d00000018d08d00000018e08e18708718a08a18f08f18608618808808300000018e08e18708718a08a18f08f18608618808808300000018808800000018308319009000000018308319009000000018908900000018908900007f07e07d07b07a07906f06e05305200009108f08908a08b08e08c086082,
    0x18a08a00000018a08a00000018808800000018808800002f02e02b02a00008f08a08b08208e088086089,
    0x19109118d08d00000019109118d08d00003f03e00009208208e08c08908708a088086,
    0x19109118d08d18a08a00000019109118d08d18a08a00000018308319009000000018308319009000000018308319109118a08a00000018308319109118a08a00000018c08c00000018c08c00007f07e03f03e01f01e01b01a00008a08f08208c08908b087,
    0x19009000018500008500005800a00018708718408418508518308319009000018500008500005800b00018708718408418508518308319009000000019309300000018608618308319309318408418d08d18b08b09100000018608618308319309318408418d08d18b08b09100000018308319309318a08a00000018308319309318a08a00000018808800000018808800006005f05e05004f04e01f01e01b01a00008a08f08d08208708b088089,
    0x18308300028608600038618600005102b00018c08c18b08b18d08d18308318908918608600028608600038618600005102a00018c08c18b08b18d08d18308318908918608600000018608600007c07b07a07900008208c08b08a089088087,
    0x18f08f09118408409018a08a00000018f08f09118408409018a08a00004704600008f08308908708208a08d08c086,
    0x08208c087089088086,
    0x19109100028308300038318300004603400018608618908918408418208219109100028308300038318300004703400018608618908918408418208219109100000018408400000019309318b08b18708718408409000000019309318b08b18708718408409000007807707605805705600008208f08a08d08708b08608c,
    0x19009018208209118a08a00000019009018208209118a08a00000018908900000018908900005705605305200008f08a08308908b08d08c086,
    0x18908900000018908900006306200008f08308208a08908c08b08d,
    0x08208a08d08b08708608808c,
    0x18b08b00000018b08b00000018c08c00000018c08c00005705605305200008209208c08b08308d087089088,
    0x19009000000019009000000019209218808818608618708719009018f08f08200000019209218808818608618708719009018f08f08200000018808800000018808800007f07e07b07a05305200008f08508308209208808b08d08c089086,
    0x18a08a18608618808818208218508508319109100000018a08a18608618808818208218508508319109100001f01e00009208908708d08b08608808a08208e,
    0x18308319209218b08b00000018308319209218b08b00003b03a00009208908808708208c08a,
    0x18808818608600000018808818608600000018908900000018908900005f05e05b05a00008209208508d08808908a08708e,
    0x38518500038518500028508500028508500004b04a02702600018a08a18208218508518308300000018a08a00000018a08a00000018508500000019009018e08e18a08a18908918708718508509200000019009018e08e18a08a18908918708718508509200000018c08c00000018c08c00000018808819309308300000018808819309308300038518528508518200038e18e18d08708308500028e08e08d18718318500028508538518508200007006e06c06a00018e08e18b08b18408418c08c08318208209300038518528508518200038e18e18d08708308500028e08e08d18718318500028508538518508200007006f06c06b00018e08e18b08b18408418c08c08318208209300007006f06e06c06b06a02f02e00f00e00700600008d08c09008208908708b,
    0x18a08a00000018a08a00000018f08f18c08c18a08a00000018f08f18c08c18a08a00000018808800000018808800000018808808309300000018808808309300003f03e01f01e00f00e00700600008409308208908808708b,
    0x19009008300000019009008300000018c08c18208219309308f08300000018c08c18208219309308f08300039119108a08500029109118a18500003603400018708718608618208218808808309300039119108a08500029109118a18500003703400018708718608618208218808808309300004f04e04704600700600009308508c08908b08e087] = some [] := by
  decide +kernel

-- p = 37, a1 = 2, a2 in [2, 4], 100 certified tuples
theorem c1 : mainCheck2 37 2 2 3
    [0x18c08c00000018c08c00000019109118a08a19009018408418c08c18808809300000019109118a08a19009018408418c08c18808809300000018508500000018508500007e07c03e03c01601400009208808308208b08609108e087090085,
    0x19109119009018408418508500000019109119009018408418508500000018508500000018508500007607405605400009308b08308709008508f08408d,
    0x18f08f18508500000018f08f18508500000018e08e18b08b18208218608600000018e08e18b08b18208218608600000018508500000018208218f08f18808800000018508500000018208218f08f18808800000018208218808818508500000018208218808818508500000019209218e08e18608608208a00000019209218e08e18608608208a00005e05c04e04c01e01d01c01b01601400d00b00008a08308f082092088084091086087,
    0x18f08f00000018f08f00000018d08d19209208a08318608608800000018d08d19209208a08318608608800000018308318908918408400000018308318908918408400000018508500000018508500004e04c04504302e02c00e00c000089092088091082090085086087,
    0x18908918408400000018908918408400000018f08f00000018f08f00000018208209208a00000018208218708709208a00000018208218708709208a00000018508500000018508500006e06c04e04c04704504300e00c00009208808209109008e087086085,
    0x19009000000019009000000018f08f00000018f08f00000019209208a18708708208800000019209208a18708708208800000018508500000018508500005e05c04e04c04504300e00c00008909208809008308d08f087085086,
    0x18c08c18408409300000018c08c18408409300028c08c00028c08c00003b02f00019209219009018e08e09308308b00028c08c00028c08c00003d02f00019209219009018e08e09308308b00000019009000000019009000001e01c01501300e00c00009208808208f08508e086087,
    0x18508500000018508500000e00c00009208808208f08508e086087,
    0x19309300000019309300000018a08a00000018a08a00000018c08c09300000018c08c09300000018308309218e08e18b08b18a08a08208800000018308309218e08e18b08b18a08a08208800007c07804b04703c03800b00700008608208708e08b08908309108a090085,
    0x18a08a18908908800000018a08a18908908800028408408519018f00028408418509008f00000a00400018408408818308318b08b09308c00028408408519018f00028408418509008f00000600400018408408818308318b08b09308c00004b04700b00700008708908d08309008b08508f084,
    0x09300000019109118b08b18e08e18408400000018e08e00000018f08f18908918808818c08c18408400000018408400000018f08f18508518408418308309300000018c08c00038c18c08538418400028c08c18528408400006703400018608618508518308318c08c18408400000018308300009300019300029009008900039019018900007f04102c01600019009018208218d08d18a08a18808809300000018808800000019209208200000018308308c08808209200007f07e07d07807605c05805604c03f01f00f00700009208608208908509108308f08a08d087,
    0x19309300000018a08a00018b08a00008b18a00002c01600018508518a08a18808818208209300000019009000000018e08e18d08d00000018408400000018808800000018f08f18d08d18808818408400000019209218608608200000008808c00007f06f03f03e03d03601f01600f00700008e08808409208d08909108f08c08b087083,
    0x18c08c00000018408400038318300028308300004c01600018f08f18c08c18908918d08d18a08a18808800000018f08f18508518308318208209300018f00008f00006505400018e08e18808818408418308318c08c00038418438c18c08500028408428c08c18500002701400018608618508509318c08c18408419109100000018308300000018808800000018b08b09318808808200000019009018508508200000018708708608e00000009008500007807605f03c03803602c01f00f00e00d00a00008608a08908209208b08508808d08308e091087,
    0x19309300008f00018f00005402500018308318f08f18c08c18808818408400000018408400000018808800000019009018508518308318208209300000018c08c00038c18c00028c08c00002701400018608618508518408418308309318c08c00000018308300000018c08c18208209318808800000018a08a00007f07807605f03c03803602c01f01b00009308209108908608309008a08d087,
    0x18f08f18c08c18908918808818408418308300000018408400000018808800000018f08f18c08c18a08a18408418208209300000018c08c00038418408500028408418500006705400018708718508518308318c08c18408400000018b08b00028308300038318300005604c00018e08e18908918508518c08c09318808800000018f08f00000018308318208219209218f08f00007807605f03c03803602c01f01c01400008b08808308908408209208608e08a09108d087,
    0x18c08c00000018408400000018808809300000019009009318808800000018b08b00000018708708c08800003f03601f01600f00700008808509208608e08d09008709108b083,
    0x19209218708718608618e08e18808800000018e08e00000018208218e08e09200000018808800000018408400000018c08c09300000018908918a08a00000019009009318c08c00007f06f06703f03601f01b01600009308808608a08d08909109008c08b087083,
    0x18808800000018408400000018208200000018208219309300000018c08c09300000018f08f09300000018c08c00000018f08f18d08d18c08c18408400000018308318408400005f05604003c01f01c01801601400008808209208608308f08e08d08409108b087,
    0x18e08e00028608618d00038618608d00007301d00018908918b08b18808818608618e08e00000018208200000018a08a00000018c08c18808818508518308318208209200000008e18708718f08f08500000018308300007f06f06005c05803901c00009008608508a08809308308f09108d089084,
    0x19109100000018f08f00007206a00009308508f08708b09108909208308408d,
    0x09008500000009008500001200a00008809208608308209108b08e087,
    0x18f08f18908918808818c08c18408400000018e08e18b08b18a08a18808818608618c08c00000018608600000018608608c00000018f08f00000019209218208208c08800000009318c08c00000018408400000018e08e00000018908900000008209200007e07707506704c04703f03e03d02c00700009108608308f08d08909208b08208a08e090087085,
    0x18c08c00000018408400000018d08d00000018908900000018208209200000018f08f18d08d08c08918708708a00000018f08f18908918808818c08c18408409300000018b08b00000018a08a18708709208808200007f07e07d06c04704303e03700700009208c08b08909008d08308a08608208f08708e091088085,
    0x19109118b08b18e08e18408400000018f08f18408418308318908918808818208200000019009000000018208209108e08a08700000019209208808200000018c08c09300000018408400000018d08d00000018608608c00000018308308c08808209200007e07005e05104703f03e03d02700700009108e08809008208b09208a08908d08308f086085,
    0x19009000000019209208200000019009019109118e08e18d08d18408400039119108308418500029109118318408500007c02c00019309318408409018608608708e08a00000018608608209208c00000018908908808c00000018d08d18a08a08c08808900000018908908818308309208c00007e06705e05102700f00b00700009309008809108e08b08708508a08908f08d086083,
    0x38c18c08600028c08c18600003701c00018608618b08b18908918408419109118808818508509300000019009018508518308300000018b08b18e08e00000018708708608e00038c18c08600028c08c18600003702c00018608618b08b18908918408419109118808818508509300000019009018508518308300000018b08b18e08e00000018708708608e00002e02c02702501e01c01701500008b08608309208e08d08809108208a087090085,
    0x18608608c00000018808818308309318608600000018c08c18808818308300000018908909318308300007703702c01c00009208308908609108208b08e087090085,
    0x18808818c08c00000019209218408418d08d18c08c18a08a18708708800000018408400000018608608c00000018f08f18808818c08c18608619009018a08a18308300000018908900007706705e03702c01c00009309108e08308b08608908508d08209008a087,
    0x18608600000018908918808818408418308318208200000018b08b18908918608608c00000018f08f00000018908918408400000018b08b00000019009000007706003702c01c01400c00008a08808509208d08608408209008b08e087,
    0x18908900000018f08f00000018a08a00000018608608c00000018808818608618708718b08b19109118508509300000018508500000018e08e00007c06c06305703e02c01700009208808308b09108508708208609008e08a,
    0x19309318b08b18908918408418308300000019009018508500000018f08f18408418208218308319209200000018f08f18e08e18d08d08a08700000018508500000018708709218208208800000018608608708e00007c06e06c06102c02702500008f08809308d08308908609008508708e08209108b,
    0x18308300000019009000000018e08e18a08a18d08d18408418c08c18508509300003c02c01e00009208b08908308f08a08608808208708e091085,
    0x18408418908900000018408418908900005c03c00008609308808308208709108e08b090085,
    0x19309318b08b19109118e08e18508500000018b08b00000018708709218208208800000018208209218808818508500000018608608708e00000019009008f08500000018908900005e05704704604504203c00008e08b09309108508d08c08908708208608309008a,
    0x19209200000019309300000018208200000019009008500000018308309300000018b08b00000019009000000018308318b08b09308208800007806005804201c01700e00700009309208a09108808208d08608508e08309008b087,
    0x18b08b18308318608618908918408400000018c08c19209200000018b08b00000018c08c00000018208200000018b08b00000009008500000018f08f18908918808818408409300000018308309300007c07407306005805704201e01c00009308d08209008b08808708608509108308f08e08a,
    0x18908900000018808800000018a08a08900000019309300000019009000000019209218708708808200000018608608708e00000018b08b00007c06f06b06004e04704501700009308908809008d08608208f09208308a09108708e08b085,
    0x18c08c00000019309318c08c18408419009018e08e00000018808800000018508500000018308308c18708709208208800006005e02f00c00700008d08b08908309208608f08208a08808e087091085,
    0x19309300000018308300000018908918408400028808800038818800002f01e00018f08f18a08a18208218c08c19209200000018f08f00000019009000000018a08a18b08b09208308200006005c03c03402c00c00400008908309308808608408209008508709108e08b,
    0x19309300000018c08c18908908800000018a08a08900000018408400006004f04b03e00009108b08408209308f08909008308a08d086,
    0x18908900000018208218808800000018508500000019109118e08e08208a08700000019309300000019309300000019309318208200000018f08f00000018f08f19009000000008f09000007c06e06a06106004003002c00c00a00008209008a08508408308608708f08e09208d08b,
    0x18708718308318f08f18908918508500000018b08b00000018908900000018308309300007c07303c01c00009308f08409008808708509108308a08608e,
    0x38918900028908900007a02300018808818508518408418308318908900000018308300000018808800000018808818c08c00000018308300000018b08b00000019009018808818508509300000008409008f08500028508518e18418328c08c18209300028508508e08408328c08c08219300000f00900018f08f18708708818e08e09308200005c05403f03701c01700e00a00700009008d08309308a08508608f08208b08e087,
    0x18b08b00000018e08e18608618a08a18308309100000018808808c00000018808809300000018308309308800004702201f00e00700008508d08809008a09308f08708e08b083,
    0x18c08c00000018908900000019209218708708200000019309318808800000009318d08d08c18b08b18308308908800007f07b06704e00b00009008f08d08a08908808608709308509108e08b083,
    0x18c08c00000019209218308318b08b18c08c18908908800000018a08a08900006f01f00b00009309008e09108f08708908d08608a083,
    0x18208218808800000018408400000018208200000019309300000018f08f00000018308318408409300000018308318408418b08b09308c08900000008f09008508400006e06a04003002c00c00b00a00009109008508a08409308708608308f08e08d08b,
    0x18708718a08a18908918808800000019009000000018908900000018d08d09318308308b00000018808818908900000018f08f08308900000018608609208c00007706e05b01b01701300700008c08a08908808709109008508308d08f08e086084,
    0x19109100000018408409000000019209218d08d09109018408408708b00000018808818908900000018d08d18808808a08900000018608609218308308808c00007e02a02901701300700008c08508e09308809008d08908408f083,
    0x19009000000018908908800028708700028708700007d03f00018d08d18c08c08308a08808900000019009019109118a08a00000018308318408409300000018f08f09018508508400000018308318608609208c00007a04704302c00c00a00700008808b09308509008608908308408f08d,
    0x18308300000018c08c18a08a18b08b18408418208219209208300000018b08b00006002c00c00009108e08608209008708508408f08d08b,
    0x18908900000018f08f00006c06200008b08309008708408508f08608d,
    0x18a08a18508518608618908918308300000018508500000018308300000018f08f18b08b18a08a18408419309319109100000018408408309300000018408408309308c08b00000018b08b18508508308400007c07205c02c00c00b00a00008908808b08308708609008408508f08d,
    0x18808800000018708700000018f08f08218a08a18708700000018208200038818800028808800007804100018f08f18708718e08e18308308200000018c08c18e08e08200000018f08f00000018c08c00000018408418b08b08300000008f09000007707507104003803703403002402200008f08c08708e08409208a09109008608d085,
    0x19109119009018708718908918808818308300000018308300007c05c00009308309108709208e08f08508d08b084,
    0x18908900000018c08c00000018208200029109128c08c00039119138c18c00006700900019009018908918708718208218b08b18808800000019109100038518518f00028508508f00006600a00018508518208219109118e08e18608608700000018808800000018a08a08900000018608608708f18408408d00000018c08c18d08d08909308b08300007b07707006f06e06d05701b01900b00008d08c08b08809309008308f09108508a08608e084,
    0x18c08c00000018908900000018a08a08800000018f08f18908918308308b00000018e08e08800000018a08a08900006705b04701b01700b00009108c08909309008f08508308e08a08608d084,
    0x18908918708718508518308300000018508500000019109118908908700000018408400000018308300000018a08a08900028308309318400028308319308400000c00200018808818408418c08c09308308b00007c07a07906205c04b00b00009208c08908708608b09108508309008e08f08d084,
    0x19209219009018908918708718508518308300000018408400000018308300007c06205c00008b08508309308908f08408d,
    0x18908918808818308300000018508500000018308300000018f08f00000019009018a08a18b08b18c08c08309300007c07205c02400400008a08708908308608b09308e08508408f08d,
    0x19209200000018308309300007f00700009008908709108f08e08808d08c08409308b083,
    0x19209208200000019309300000018308318a08a18f08f00000019109118b08b08208309300003802802400400009108c08708808608508408f08e08309308d08b,
    0x18a08a18908918608608200000018808818e08e00007701f00009108e08c09008b08808f08409308908d083,
    0x18508500000018408400000018308318a08a00000019009018a08a08208309300007a06a02400400009108808508b08f08408908309308608d,
    0x28b08b00038b18b00005c03300018f08f18608618308318908918508500006a00009308508e08d08708c09008b08308f084,
    0x19009018508500000019009018508500007206a00008508b09308908308f08408d,
    0x18608618e08e08718f08f18308308a08900000018608618e08e08718f08f18308308a08900006105100008f08508308b09308408d,
    0x19209218c08c18808818608618708700000019109119009018c08c18808818608618708700000018708700000019009000038718708928408400028708718938418400005602e00018b08b18508518408419009018708700000018908918808818608618508508200000018508500000008200000018c08c00038818800028808800008200018200007804103901000018408418308319309318f08f18e08e08200000018f08f00000018408408300000018508509008f08308400007f07e07d07a07905c04c04003f03803402402200008b08408308a08909308509108608e08d,
    0x19109119009008200000018308318a08a00000018f08f00000018c08c18b08b18a08a18408418308308219209200000018408408300000018f08f18908908308508400000019109119009008200000018308318a08a00000018f08f00000018c08c18b08b18a08a18408418308308219209200000018408408300000018f08f18908908308508400005c05405204c04404203c03403202c02402200008708508f08308409308b08d,
    0x18c08c18908918308300000018c08c18908918308300000018308300000018308300005c05804c04800008a08608208408c083092088087,
    0x18d08d18c08c08418808818208208f08500000018d08d18c08c08418808818208208f08500001200a00008808308209208a086087,
    0x18f08f09018508500029209208308c18800029209218318c08800002300700019209209018208218608608e08a00000018f08f09018508500029209208308c18800029209218318c08800001300700019209209018208218608608e08a00002602501601500008408508c083082092088087086,
    0x18c08c18308300000018c08c18308300004c02c00008308608a085082092088087,
    0x18808800000018908900004c02c00008408308b08908608808508a082092087,
    0x38618600028608600006602f00019109118808818208218508518308300004c00008e08308408d08a082092088087086,
    0x19309300000018a08a00000019309319009000000018808800000018808800000018808818c08c18e08e08a00000019209218208209018608608e08a08500000008808c08309200007f05f05c04f04c04704504300008b08908309208f08409108a08208d088087086,
    0x18308300000018808800000018208218f08f18a08a00000019209218608618e08e18708708208a00006c04c00f00700008f08908308608809208508209108a087,
    0x18908900000018c08c18908900000018208219209208a00000018808808c18308309200000018508509000000018708718608608b08e00028408400028408400007e07900018e08e18708708209008f08500006c04f04704301601500600009008608a08308c091085082092088087,
    0x18b08b09300000018a08a00000018c08c18908918808800000018908909318608608208a00003f01f00f00700009008e08409108908309208808d08208a087086,
    0x18a08a18608618508518208200000018208200000018f08f18d08d18808818608618a08a18908900000019209208208a00000019209208208a08e08600000018608618308308209200000018308300007006804f04704504302c00008f08509108208408609208c083088087,
    0x19009018508518208200000018208200000018308300000018808800000018c08c18808818708718608618e08e08208a00007006802c00f00700008f08408508209108608a08309208d088087,
    0x18508518408418c08c18a08a18908918208200000018208200007006800008a08208908408b08d088083092087086,
    0x18c08c18a08a18508518408418308318208200000018208200000018808800007006800c00008508808308209208a086087,
    0x18508518408418308318208200000018308300000018908918508508400000018208200000018f08f08500028208209208a00028208219218a00004700300019209218f08f18708708a08208600000019209200007006c06a06804604500c00008f08e08b08508408608908308d08208c088092087,
    0x18a08a00000018a08a00000018508500000019009018a08a00000019309319009000000018808800000018308300000018808818c08c08a00000008808c00000018d08d18908918708718808809308f08400007f07807003f03c02f02c02702300a00009309208c08308f08209108408d08808b087086,
    0x18508500000018808800003000c00008208c084091083092088086087,
    0x19309300000018208200000019009018b08b18608618908918a08a18208218808800000019009008500000019109108208a08608e00000018308300000019109118e08e08509000006005804f04604501c00600009308509108208e08609208c083088087,
    0x19309300000018208200000018508509008200000018d08d18608609008208b08e00000018808800000018a08a08f08209008500006005804604500c00600008c08b085083082092088086087,
    0x19209200000018508500000018208200000018c08c00000018c08c00000018808800000018308300000018708708c08808300028f08f28b08b08708319000028f08f28b08b18718309000000d00600018b08b18908918808809308f08400007c06005803f03c01f01c01300a00009309008509208d08208808608408309108b087,
    0x18508500000019209218508508200000018808800003002800c00008508b08208c091083092088086087,
    0x18a08a00000019309318a08a00000019009000000018e08e08a00000018808808a00000018e08e00000019209200000018e08e08a18808818708700000018e08e08a18808800007f07705e05d05704f04c04b04700009309109008b08208809208d087089086084,
    0x19309318d08d18808818608608a00000019009018b08b18e08e18508518208200000018e08e00000019209200029209208300039219218300004e02800019209218908918808818708708a18e08e00000018608600000019009000028208200038218200002c01800018308319009018d08d18708718e08e08a00000018808800000018208219309318b08b08a18808800007707006f06c06b05703e03d03702700009008608209309208508b09108f08d089087084,
    0x18e08e18a08a00028708700038718700007b01d00018908918808818608618e08e18b08b00000018a08a00000018208200000018808800000018c08c00000018c08c08a18608608b09308200007706706005803701700700009209008508209108f08a09308c08308408908d086,
    0x19109100000018608618508519009008e00000018808800000019009018b08b18e08e18508518208200000018208219209208a00000018608600000018c08c00006e06d05704003702701700009008f08309109309208b08708c08608d084,
    0x18f08f18e08e18d08d18c08c18608618b08b08200000018208200000018608600005704001700008909309108d08c084083092088087086,
    0x18c08c18808818508518308318208200000018208200000018508518308309200000018208200000018b08b00000018808808300029309318f18b00029309308f08b00000d00600018b08b18808809308f18408408309100006005805405001700c00a00008d08809208608309108508209308e08709008b084,
    0x19009018608618e08e18b08b18a08a00000018b08b00000018508500000018208200000018208200000018c08c08300007f06f06005805001400008209109008b08908708309308c08d086084,
    0x18e08e00000018508500000018a08a00000018c08c18808818308309200000018208200000018308300000018408408f00000018608619309318208208f08e08b00000018b08b18208209108f08400007d07006005c05002c02602502200008f08e08808508908208709008b08409308c08309108608d,
    0x18208200000019009000028808818e18d08418f00038818808e08d18408f00004500600018b08b18808818408408f08209100000018508500007005004203000008208709008f09108508308d08609308b084,
    0x18c08c00000018e08e18608618508508200000019309300000018508500006b03802801800008d08209108509208b08408c086083093088087] = some [] := by
  decide +kernel

-- p = 37, a1 = 2, a2 in [5, 6], 98 certified tuples
theorem c2 : mainCheck2 37 2 5 2
    [0x18808818208208f09008500000018808818208208f09008500000a00600008808b09208a082087,
    0x18808818d08d18a08a08c08900000018808818d08d18a08a08c08900000018208209208a00000018208218808809008f08500000018208218808809008f08500004b04704300a00600008809209109008e08a086087082,
    0x19109118408409000000018708700000019109118408409000000018708700028408400028408400003e03500018908918708718208209008f08500028408400028408400003e03900018908918708718208209008f08500005a05905605500a00600008d08908808a087092083086,
    0x18a18608e18500008a08618e08500004a04100018e08e09319109108408509000018a18608e18500008a08618e08500004604100018e08e09319109108408509000000a00600008809208b08208e086087,
    0x18808818208208f09008500000018808818208208f09008500000a00600008809208208e086087,
    0x28208219200028208209200004301300019209218f08f18308318708718608608d08a00028208219200028208209200004300b00019209218f08f18308318708718608608d08a00005104900008c087089085088086092082,
    0x18908900000018908918c08c18a08a00000018608600000018908900000018908918c08c18a08a00000018608600000018c08c18908900000018708708a00000018308318208219209208418608608a08700000018c08c18908900000018708708a00000018308318208219209208418608608a08700000018208209200007707307106f06b06905705305104f04b04904300009008e091086087092085088082,
    0x08c08309208a00018c18319218a00005300300019209209109018208208a08700008c08309208a00018c18319218a00004b00300019209209109018208208a08700005104900008d089085088092083086,
    0x08b08508809208a082087,
    0x18308319209218a08a08c08900000018308319209218a08a08c08900000018208209208a00000018708718608609108b08e00000018708718608609108b08e00006305304302901900009108608a090085092087088082,
    0x19309300000018a08a18808818208218908900000019309300000018a08a18808818208218908900000018508500000018508500007006806005802601600008909008a08308d082086087088092085,
    0x08a08408909208b082087,
    0x08408c08a08e088086092082,
    0x18708708a00000019209208308c08808a00000019209208a18708708318608608800000019309318c08c00000018a08a18808800000018208209200006906306105f04f04300009309108f08508809008409208d08b089087086082,
    0x18f08f09318208208808c08a00000018508500002301600008908609108508809009208a082087,
    0x18608608c00000018d08d18808808c08a00000018208209200007306304300009108e08c08a08908609008808509208b087082,
    0x18508508400000018f08f09308808c08308a00000018908900005602301f00009108d08409208a08808c08e090089087086082,
    0x19209218208200000018808818d08d08a00000019209218208218e08e08d08a08600000018908900000018208200000008209200006806306105805404300009108a08908308809208608408209008b087,
    0x19209218208200000019109118908918c08c18b08b18408400000019009018508518408418208218c08c00000018208200000018808808c18608608300000018d08d08808a00000018208218f08f18a08a08908800006806005805403302300700008508309108f08b08d08409208208808a08608e087,
    0x19309300000018f08f00000018708708a00000018808800000018b08b18308318c08c18908918408400000018908900007006e06906806005800008f08d08308b08a089082088087086092085,
    0x18f08f00000018408418308300006805800008c08308208a088092085086087,
    0x18308300000018808800038618608c08e08708a00028608618c18e18718a00006300300019209218f08f08a18708708808308600000018908900007806806105800008308c08a08808908608508e08b082092087,
    0x18908900000018708718a08a08900000018608608c00000018208209208a00007f06305304300009209108508d08709008a08e086088082,
    0x19309300000018f08f00000018a08a18208209000000018208209108e08a08700009208c18628408400019218c08628408400000e00900018c08c18708718208209008f08500007006804a04900600008a08208908d08308408809208e086,
    0x18c08c00000018a08a00000018708709208a00000018608618308318208209208a08700000018d08d18a08a18608608c08900008708a00018618908208519200008608918218509200018718a00006306102302100018d08d09218208218608608900000019109109018208218b08b18608608708e00000018708708a09218208208800007f06f06306104704302902300009309008908f08d09108e08508a088087086082,
    0x19009000000018808800000018708708a00000019209209018208208a08700000018f08f00000018e08e18c08c18708718808818d08d00000008818208208c08309200007006806306104e02f02300009008a08808309208208908408f08d086,
    0x18808808900000018608618308309200000018708708a00006706304300009008c08909208808608e09108508f08a087082,
    0x18908900000019009000000018708700000018808800000018f08f09000000018708708a00000018508500000018f08f08809018608608408d00007807006906804e04302602500009008c08908d08808308b08208a09208f087086085,
    0x18708709208a00000019309318908900000018b08b00000018e08e00000018708718208209208a00000019309318908900000018b08b00000018e08e00000018708718208209208a00006305f05b05904303f03b03902300008a08708609009108e085088082,
    0x18908918c08c18b08b00000018708718a08a09200000018e08e09100028f08f08508218300038f18f18518208300005802000018208218508509108b08e00000018208218808808f08500000018908900000018608618d08d08c08908a00007306304a04904203f02300009108809208d08909008e08708a086082,
    0x18908900000019209200000018208209208a00000018208209208a18708708600000018d08d18808818708708a09208200000018a08a18708718f08f18808808208500000019209218308308908c00028608618e08a00008219200018209200028608608e18a00006306104304100018308308918608618708708a00007807406306104304203302300009108c08408b08e092085083090086082088087,
    0x18c08c00000018c08c00000019209200000018608608c00000018208209200000018f08f18708708209008500000018808808c08900000018608618308309218708708a00000018e08e00007f07807407306304202702301b00009208709009108c08f08308d08a08608208e088,
    0x18908900000018908900000018a08a00000018808808900000018708708a00000018b08b18208208709108e00000018608608908c00000018508500000008c18308308a18208209200007f07806f06706304903302602300008a08209109008908d08b092083088087086085,
    0x18408400000018208219209208c18a08a00000018808808900000018708709208a00007806302702300009008e08a083082091092087086088085,
    0x18408400000018508500000018708708a00000019209218208208a08708600000019309300000019009018f08f18508508400000018308300000018c08c00000018b08b08c18308318208209200007806606306106005e05803f02300008f08c08908409108308d09208808708b08208509008608e,
    0x18f08f00000018a08a00000018c08c08908800000018e08e18c08c08818708708208a00006e04f04704300009008f08e08408809208a08908d083086,
    0x18e08e09100000018208209108e08a00000019209208208a00000019209208218608608e08a00000019309300000019309318b08b18c08c18808818308300000018508518308308a08209200028408408b18618900038418418b08608900004003b00018c08c18908909318708709008f08500006a06906306106005802300600009309008208f08d08908408b085092088083087086,
    0x19309300000018908900000018708718608618e08e18d08d08208808a00000018808808c08900000018f08f18908918608618508509308400008818900028308319218c00028308309208c00018808900001701300700300018f08f08c18608618d08d08400000018808808908c18608608300000018d08d18b08b18608608c08908800006005804301701601501300700009108408208a09208908508f08708808308d086,
    0x18f08f09000000018d08d00000018508500000018708709008f18508508800000018f08f09000000018d08d00000018508500000018708709008f18508508800004e04d04604502e02d02602500008a08d089088085092083086,
    0x18708708e00000018a08a18808818208219309300000018808800006903002800008d08a082089083087088092085086,
    0x18408400000018908900000019009000000018508500029209228208208800029209228208218800004302300019209218f08f18608608208a08700000018308300000019009000000018f08f00000018d08d09008f08500007e07806e06606105803002800600008e08908808408308208f08b08708509208d086,
    0x18c08c18308318208218a08a18808800000018808800000018408400000018e08e18908918408418308319309318c08c00000018908908808c00000018908908808c09208300000018f08f18308308808900006005804e01f01701300700008a08708808309108208908408f08d086,
    0x18908918808800000018808818908908c00000018908918808819209208c08b08300000019309300000018808800000008808900006f04704303002800700009308f08c08208d089083091088087085086,
    0x19109118508518208219309300000018208200000018b08b18e08e00000018e08e09100000018a08a18508509108608e00000019109118508518208219309300000018208200000018b08b18e08e00000018e08e09100000018a08a18508509108608e00005805405305205105004c04b04a04900008b09208508e08608f082088087,
    0x18c08c18308300000019009018d08d18608608b08e00000018c08c18308300000019009018d08d18608608b08e000058051050049000083082092088085086087,
    0x19109118408418308318208218908900000018208200000019009008f00005004c01600009108808509208609008208e08b087,
    0x19309318308300005000008909208808209108508e086087,
    0x18a08a18508518608618c08c18b08b18308300000019109100007c07a00008509109208c08d09008608208e088087,
    0x18c08c18d08d08900003700008d08509208809108208a08e087086,
    0x19209200000019209200000018708709208a00000018508500000018208209200000019009008500000008a18608619109108508e00000018b08b00000019109118208218b08b18708709008408f00007c07807105805405205101b00600009108508409309208d08808e08609008208b087,
    0x18f08f18408418208218308300000018708700000019009000000019209218708718208209018b08b08e00000018808800007807105805103700008d08909008f09308209108e088085087086,
    0x18908900000018308300000019009018c08c08409300008b08318a08e18718f08500018b18308a18e08708f18500000d00700018e08e18a08a19009008909308308b00000018808808409008f08500006005c00e00b00600009108509208808608c08208f08e087,
    0x18308300006000009208908f08608808208e091085087,
    0x18908900000018508518408418308318208219209200000018908900000018508518408418308318208219209200000018b08b00000018b08b00007006c06005c02b01b00009209309108508609008b08208e088087,
    0x18c08c00000018c08c00000018808800000018808800007006002701700008f08609308708208e091088085,
    0x18e08e09108500000018708718608608509108e00000018908900000018908918c08c18a08a18608618308318208200000018f08f08400000018808808408f08500000018e08e09118708708f08500028c08c18718a18900038c18c08708a08900007d07700019209218a08a19009008909308308b00006206106005c02e02602200b00009309108909208c08808308d08b08e086082090087,
    0x19009008f18508500000018208219109108b08e00000018c08c00000018e08e08f18708709108500000018a08a08900000018f08f18208208c18a08a08908800006206106002201700700008d08508309209108908208e08a087086,
    0x19309300000018308300000018b08b00000019009018e08e08509108200000019309300000018308300000018b08b00000019009018e08e08509108200005004c04b04203002c02b02200009209308208e08608b08f083088087,
    0x19209200000018608600000018c08c00000019309300000018308300019008828508508200009018828508518200006102200018e08e18408418308309108509000000019309300000018308300000018808809308b08300007c07b06005004c04203002c00b00009109208209008c08608d08f08308b08e088087,
    0x18c08c18308318508519109118a08a18208200000018a08a08900000018708708a00000018e08e09108200000018608608a08209108e00000018f08f18d08d18c08c18408400000018c08c00000018808800000019309300000018808808408f09008500007c07707106206106005f05705000600008f08408209309108d08e08509208808608308b087,
    0x18308300000018508500000018a08a09208200000018908918708718808818e08e08209108500005002802402200009308f08c08308208e092085088086087,
    0x18908900000018208200000018308300000019009008500000018f08f18a08a18608618c08c18408400000019209200007006c05004604003c00008309108809208d08608508209008e08b087,
    0x18c08c00000018b08b08c00000018308300000019209218a08a18608618908918408400000018908900000019209200000018b08b18a08a18808818608608c18908900000018508500000018508518308309208200000018f08f18708709108209008500007c07b05004003f03803702802402200009209008f08a08209108508d08608e088087,
    0x18c08c18908900000019109109008218b08b08e00000018908900000018f08f18908900000018808808900000018808800007706104003803702800008209308a089083091092088087086085,
    0x19009018208200000019009018208200004802800008209208808508e086087,
    0x18308300000018c08c18b08b18608618908918508518308308400000019309300000018508500000018408400038818800028808800002e01700019209218f08f18b08b18208218c08c00000018d08d08c08918808800007006e05004804003c01700008b08909308f08a08608508808209108e087,
    0x28208200038218200003900800018a08a18708718d08d18908918508500000018908900000019209200000018b08b18a08a18908918808818608608c00004003f03803700009308f08d08508808708409108208a08608e,
    0x18e08e18208218a08a18908918508500000018508500000018a08a00000018e08e18608618308318208218a08a18508500000019209200000018308309200000018808800000018f08f00000018f08f18808809008500000019109118a08a18708709309008408f00007006e06c06a06005c03f02e00e00600008d08409008e08509308f08608209108b087,
    0x18c08c00000018d08d18a08a18908918708708c00000019009000000018308300000018e08e18208218a08a18908918508500000019209218508500000018308300000018808808c00000008408f00006005705004c04003002c01f00600009109008608c08708408308f08209308808d08e08b,
    0x18308300000008409008f00000018d08d18808818508518408418208218908900000018308318208209200000019109108500005004603002c00600009308f08c08b08309008209109208808608508e087,
    0x18308318b08b08209000000019209218708718e08e09008208b00000018808800000019209200000018908900008200018200003901800018808818608618908918408419209200000018b08b18a08a18908918808818708708c00000019309300000018b08b18308308200000019309300000018a08a18308309208200038a18a08b18818900038928918908938518508608200038928918908928508518618200028a08a18b08808900004003f03002f00019309318a08a18608609100006206104704003f03002f02802401801401200008509008a08608408208f08308b09308e088087,
    0x18c08c00000018a08a18808818908918208200000018908900000018908900000018808800000019209200000018b08b18a08a18808818908918608608c00000018408418308308908809300007f04003f03002802001f00700009308908208b08808308708509108d08a08e086,
    0x18a08a00000019009000000018e08e00000018808808a00000018508509308318908918408400007705604f04702a00009108b08f08408d087090092089088086082,
    0x18a08a00000019209218508518908919109118e08e18308300000018e08e00000019209200000019209200000019209218508518808818708708a00000018208200000018808818608609208208900007807006f06c06806704c04300009209108908d08208609008b08808408508f087,
    0x18808818608618408418208208300000018208200000018208200000019009000005c05404c03600008e08308908609208408709008b08508208f08d,
    0x18808800000018a08a00000018a08a18208209000000019209218a08a18408409000038318309300028308319300007004c00018608618308319209218d08d08a08700007306804602602500009308a08308209208809008708f08408d086,
    0x18808808900000019109119309300000018908918308318208200000018c08c08b09308308900000018d08d18c08c08b08918808808300000018608608c00005305004c01b01300b00009209108208c08309008508e08f08708408808d086,
    0x18e08e18608618708709018508508f08200000018a08a000042028000084089083087088092085086,
    0x18a08a00000019009018a08a18908918408418208209100000018908918208200000019209200000018308308918808818608609208200007806604c03802300009208808509308308209008b08908f08408d086,
    0x18208200000018f08f00000018408418208208300006c06204c00008909208308b09008408508f08608d,
    0x19109118208200000019109100000018908900000018308300000018308300000018608618c08c18a08a08900000018c08c18608608218d08d08a08900000008309308b08c00006c06005c02c01c01b01300b00008e08b08408c08509008908708608f08308d088,
    0x18d08d18608618c08c18a08a18908918808808200000018a08a00000018508509200007303801300009308908f090084083092088087086085,
    0x18208200000018508500000018308300000018808808900000018c08c18608608208908800000019209218608618808818208218308318f08f00000018608608309308b08c00007c07205c04b04302c00b00008908208b08308c08609008408508f08d,
    0x18708700000018f08f08218808800000019009000000018f08f08200000019209200000018d08d09008f00007507103803402402200008f08908b08408e08c08808d092086085,
    0x09300019300007f00100018708718d08d18b08b18a08a18808800000018d08d00000018808800028808808600038818818600006301b00019009018f08f18d08d18608608318808800000018b08b00000019009000000018a08a18808800000018e08e18608618208218a08a09208800000018e08e00007f07d07b07907706e06706302700009008d08a08908509209108f08408c08e086082,
    0x19009000000018a08a18c08c18708700000018a08a00000018808800000019109118308318a08a00000018e08e00000018e08e08a08800000018908900006806703f03b02e02702301b00009209109008d08208f08908808608e084,
    0x08408200018418200007101c00018908918808818408418208208300000018208200029009028408400029009028408400007e04200018908918708718608619109108d00006c06403d00009108d08c08309008e08908208a088092086087085,
    0x19109118d08d18a08a00000019209200028308300038318300006601400018508518408418908918308319209200000018a08a19109118508518208200000018e08e00000018208200000018b08b00000018908918508518708709218b08b08800007e07807705805705403703300009209008d08a08908308209108608508c08408f087,
    0x19209200000018b08b18708718508518208219209200000018908900038518500028508500005600b00019309318708719009018a08a18308300000019009000000019309300000019009018708718d08d18408409100000018a08a00000018a08a18308318408418508519209218208218e08e00000018e08e00038418418b08a09300039319338318308c08219000029309328308318c18209000028408408b18a19300006005e05004e00009218708718908908a08800007807706306005e05004e04003803701300009208708509108209008e08d08908f084,
    0x18308300000018d08d18b08b18908918808818608600028608608400038618618400005102a00018408418d08d18908918308318f08f18608600000018608600000018208200000018508508200007c07b07a07907402400008a08908309209008c08408f091086085087,
    0x18a08a00000018408400000018908918808808300000018908908808309208c00000018808818f08f08308900005804601b01300b00009308308209108708f08c08408d086,
    0x18a08a18808818908900000018808800000018f08f18908908300000018908918408419209208308c00000018a08a00000018808808900006f06304b04302800b00009308e08c09108f08d084089083087088085086,
    0x18e00008e00004703200018408418d08d19109118908918208200000019109100000019009018708719309318b08b18408400000018408400000019209200000018308309200000018608608900000018c08c00007807605805604003b03301b00009209008d08b08a09308308508708408f08c086,
    0x18a08a00000019009018e08e09100000019209218508518408419309318308300000018808808a18908900000018d08d18808808a08900000018908909208808308c00006005602001b01300b00009208809309008308908f08608d084,
    0x18208200000018f08f00000018308300000018908908808300000019309308a08308808900000018d08d18408418608608808309208c00007c06205c04b04300b00009209008b08608508308908f08408d,
    0x18208200000018c08c00000018308300000018d08d18b08b18908900028908900038918900002701a00018408418d08d19109118908918208200000018608609208900007c06305c05b04001b00009109008b09308409208c08f088087086085,
    0x18808800000018408409000000019109118d08d18708708b00000018308318c08c18508518408400000018d08d18a08a18908900000019309308308b08c00000018a08a00000018808808a08900006305605505204b04303000b00009109009308f08c09208d084083087088086,
    0x19009000000018708700008a00018a00005502e00018808818708719009018f08f18508508200038718708928408400028708718938418400005202a00018b08b18408419009008218708718608600000018908918808808300000018908918608618508518308308200000018508500000008808900038518500028508500007804100018308319009018208219309318f08f18e08e00000018f08f00000019209218f08f08208300000018d08d08b08c00007e07d07a07906305c04c04303803402402300008b09309108308409208908f08e08508c08d086] = some [] := by
  decide +kernel

-- p = 37, a1 = 2, a2 in [7, 18], 26 certified tuples
theorem c3 : mainCheck2 37 2 7 12
    [0x19209200000019209218308300000019209218308300000018208209200000018208200000018d08d09118408408f00007805c05805404800a00009108909208608408208e08b085090087,
    0x18f08f18908900028308300038318300006601300019209218c08c18408418308318208200000018c08c00000018908919309319209218808818a08a00000018a08a00000018808808200007b07807703803702400009108408209309008309208d08e087088086085,
    0x18f08f00000018f08f18b08b18908900000018b08b18308300000018a08a08200007c06b05c02400008508408209308908309208e08708d08a086,
    0x18708700000018208200000019009000000019009008218808818708700000018308318208200000018808808200000019009018808808200000018f08f00000019009008200007907807207105805405203c03400008f08308b08408508808c08e08709208d086,
    0x19109118608618a08a18e08e18508518408400000018508509200000018c08c18808818a08a18908918308300000018a08a00000018908900000018208200000019009008500000018f08f08400000018708708509108408f00000018208208c08309308b00007e06c06005c05804c02a02602200700009108c08308908408b08f08808e08708208609008d,
    0x18908900000018d08d00000018208200000018e08e18508509108200000019309300000018708709008f00000019209200000018508509200007807106c06204804204002c00009208908209309108808708308e08608509008408f08d08b,
    0x18908900000019109118208200000018908900000018908918208200000019209200000018308300000018f08f18408418308309109008500000018308300000018308319309308900000008309300007f06806005804002802201801700700009109308c08b08608508709008f08308e08d088,
    0x18c08c00000018908900000018a08a19209208200000018508509200006f04003401400008d08c084091089083092093086088087085,
    0x18708700000019009008218808800000018d08d18b08b18c08c18408418208200000018f08f00000019009008200000018c08c00000018308318c08c08400000019309319109118708718f08f18508519009008200007907104003c03403002e01400009208f08b08208e08809309109008608d085,
    0x18908900000018a08a00000019109118808808d18608600003f02f01d00008a09208b08609108508708208e,
    0x18308300000018f08f18b08b18308318508518208200000018708700000018908900000018208208309208818608608900007c06c03901f01300009309109008408d08c08809208908a08208e087086,
    0x18608600000018a08a00005d04f00008d08908608409209108a08508208708e,
    0x18a08a00028208200038218200004b02800018608618208218508518308318a08a00000018e08e18908918508518208209200000018508500000018308300000018308309200000018208200000018908918a08a18808800000018b08b08800000018d08d18408409309108f00007006e06c06a06005c04c03b01b00600009208908409108608509308e08209008b087,
    0x18208209200000018308300000019009000000019309300000018d08d08a00000018308300000018308309218208200000018608618d08d18808818708700000019309318208218b08b18e08e08a08800000018408408f00006c05004c04803d03002c01d00b00600009208f08708608508309108909008d08208809308e08b084,
    0x19009008318808800000018d08d18708718808818508518208219209200000018308318208209200000018508508200004d03002c02400008b08909108609209008808f08508e087,
    0x18f08f18908918708700000018808800000018508508b08309300007f02400700008b08209108308508d09308408e088086,
    0x18f08f00009100019100006800a00018808818708718308318208218f08f00000018308300000018f08f18e08e18d08d18c08c18308308b00000018a08a00007006f05004f02400009108508408208908309308e08708d08a086,
    0x19109118408419009018f08f18708718508500000018708700000019009000038718708900028708718900005602e00018c08c18508518408419009018708700000019209218c08c18808818708718308308200000018808800000018508518308318808818408400000019209200000018f08f00038518500028508500007804500018c08c18908919009018e08e18f08f08200007e07d07a07905c05405204c03803400009208f08509108708308408b09308c08e08d086,
    0x18d08d18608609200000018e08e18208218908918a08a18508500000018508500000009200009200038918900028908900019200006805a03300d00018908918308319109118b08b18208209200000019109100000018c08c18208218908918808818308300000018a08a00028308328208200038318338218200006703400018608618308318208218a08a18508500000018308300000018708700000018f08f08400000018708708509108408f00007d07807607006c06a06005805605003d02a02200009008f08408e08d08c08708608b082093,
    0x18a08a00000018e08e18708718308318508518208218a08a00000018f08f00000019209200000018208200000018808818308318208200000018708709018408408209108f00000018e08e18608618208218a08a18508518308309200000018508500000018308309200007807607207006c04c04203803603000009008e08c08209108408308d08708608509308b,
    0x18608600000018e08e18a08a18608618508518208200000018c08c18808818308318508500000019009008500000018b08b18208208509100000018308300000018e08e00000009218508500000018a08a00000018308300000008408f00007907005805605204803d03803002801200009008c08b08708608208f08e08408808308909308d,
    0x19009000000019209218208200000019009018e08e09100000018408408f00000018308300000018d08d00000018308300006805805204202801d01800008e08608509108d08c08308b093084,
    0x19209200000018308300008b18800018b08800002e01b00018808818508518408418208209200000018508500000018908900000018a08a00000018a08a18408418608618508500000018308318208200000018f08f19009008400000009108500007805803803603002c02a02801601200009108a08308f08208e08608808c085093087,
    0x18f08f00000018208200000018a08a00000019109100000018908918208200000018d08d18808818308318208219309318508509200007a07803c03a03801800008e08408309108b08a08c086088087093085,
    0x18408400000019109118508509000000019109119009008200000018a08a18908908200000019309300000019309300005605203402c01400c00008909008708608508b08e084083093088,
    0x08a00018a00005502a00019009018c08c18608618708718408400000018708700000019009000029009000039019000005202a00018b08b18808818708718508508219009000000018908918608618508518308308200000018508500000018208200000018f08f00000019009018308308200000019309300007e07d07a07905c04c04003803401400008308209108608b08508809308e08d] = some [] := by
  decide +kernel

-- p = 37, a1 = 3, a2 in [3, 4], 103 certified tuples
theorem c4 : mainCheck2 37 3 3 2
    [0x28c08c00028c08c00038c18c00038c18c00005605402502300018e08e18c08c18808818408400000018408400000018408400000019109100000018b08b08e18708700000019109100000018b08b08e18708700038918908c08518400038428418408400038428418408400028908918c18508400007807403803400018a08a18908918208219109108e18d08d08700038918908c08518400038428418408400038428418408400028908918c18508400007807603803600018a08a18908918208219109108e18d08d08700000018c08c00000018908918608618508518408418308318c08c09300000018908918608618508518408418308318c08c09300007807607406606506406304504303803603400009108508608d09008308a,
    0x18608608e00000018608608e00000019109118d08d08e18708700000019109118d08d08e18708700038818808c18400028808818c08400003801400018308318f08f18b08b08e18c08c08700038818808c18400028808818c08400003801600018308318f08f18b08b08e18c08c08700006d06b06506302502300008708c09109008a089083,
    0x19009018a08a18508508e18708700000019009018a08a18508508e18708700003d03b00009309008308a08508f08d08b084089,
    0x28308308400028308318400000a00600018808818408418508518c08c18b08b09308e00028308308400028308318400000a00400018808818408418508518c08c18b08b09308e00000d00b00009008d09108908f08b084083,
    0x18e08e08700000018e08e08700000018a08a00000018a08a00000018b08b00000018b08b00000018608608e08718a08a08d00000018608608e08718a08a08d00007507305505303503301501300008c09308b08d08a08908f083,
    0x18408400000018408400000019209219109118408400000018b08b00000019209219109118408400000018b08b00000018b08b08e08700000018b08b08e08700005e05c05605505405304504300008208708d09008b08308a,
    0x18708700000019109108700000018708700000019109108700029109100039119100007e02200018f08f18b08b18908918808818d08d08700029109100039119100007c02200018f08f18b08b18908918808818d08d08700000018c08c18608600000018c08c18608600028308309308d00028308319318d00001d01100018908918608609318408418a08a08e00028308309308d00028308319318d00001b01100018908918608609318408418a08a08e00007e07d07c07b05d05b02d02b00d00b00008e08d08808c08b08608508f08a089083,
    0x18b08b00000018b08b00000018c08c18b08b08e18408409308d00000018c08c18b08b08e18408409308d00002d02b00d00b00009208d08c08b08908f083,
    0x19009000000019009000000019009019109100000019009019109100000019109119009000000018b08b00000019109119009000000018b08b00000018d08d09300000018b08b18508518308318408409308d00000018d08d09300000018b08b18508518308318408409308d00000018308308400003e03c02e02c01e01d01c01b00e00d00c00b00a00008c08808b08608d08908408f083,
    0x18f19008518400008f09018508400000e00200018408408808618308309308d00018f19008518400008f09018508400000c00200018408408808618308309308d00000d00b00008e09108908f08408508b,
    0x38618600028608600005a02300018e08e18c08c18808818508518408400000019309318e08e00038618600028608600005602300018e08e18c08c18808818508518408400000019309318e08e00000018408400000019209218808819009018908918c08c18608609300000019209218808819009018908918c08c18608609300000018c08c00000018308300000018308300007c07b07807707403c03803402a02600008f08508a09108908808d087083,
    0x18808800000018808800000018c08c00000018c08c00003b03701b01700009008809108a08708c089083,
    0x18f08f08518b08b08e18708700000018f08f08518b08b08e18708700003903500008f09308708308808408d089,
    0x09308709109208408308d,
    0x18408400008f00018f00005a02b00018908918f08f18e08e18808818408400000018808818c08c00008f00018f00005a03300018908918f08f18e08e18808818408400000018808818c08c00000018708700000018708700000018c08c00000018808818208218608618908918308318c08c00000018808818208218608618908918308318c08c00007c07407306c06b05304b03c03402c00009108e08708d09008608308a,
    0x18e08e00000018808818d08d00000018e08e00000018808818d08d00000018708700000018708700000018708708808c00000018708708808c00007707306f06b03302b01300b00008908c09008a09108b087083,
    0x19309300000018408400000018908918608618308318408400000018d08d00000018608618e08e18d08d00000018808800000018308308618208208d08809200000018e08e09300000018e08e18308318908918c08c18408409300000018c08c00007f07c06c05f05704c04303f03c02c00009108d08908608808e08208508308f08c08a087,
    0x18e08e00000018408400038d18d00028d08d00005a03300018308318908918808818508518408400000018508518208208808709200000018e08e09300000019009018908918808818c08c18408409300000018c08c00000019009018408418b08b00000018a08a08b00000018c08c00007f07c06c04303f03c03b03603502c00009309008208f08808d08708908c08608a083,
    0x19309300000018f08f18708718308318908918c08c18408400000018b08b00000018c08c00000019209200000018708718b08b08c08600000018808818408418308308708608209200000018e08e09300000018408400000018908918608618308318c08c18408400007f07c07606c06406304303f03c02c00008c08208908608509208708f08d08a088083,
    0x18b08b00000018b08b18608608700038418400028408400004c01600018e08e18b08b18708718208219009000000018608600000008209208c08600000018b08b19109100000018a08a00028a08a18e08928c08c08700038a18a08e18928c08c18700007104100018608618308308b18908908d08700000018e08e00007606305f05704303603503101f00008608508f08d08708408e09208c08a089083,
    0x18d08d00000019209200000019009018d08d00000018408400000018808800000018e08e18a08a18508518c08c18708709300007f06c03f03c02c01f00008e08908208a08808409108f08b08c087083,
    0x18a08a08e18608608500000018808818508518408419309300000018e08e18d08d09300000018c08c08d00006503f01f01b00009008b08f08a09308808609208c089083,
    0x18608600000008209208600000018b08b18508518208219009000000018808808c00000018e08e18d08d09300007706305f04301f00009209108e08a08708d08609308f08b08c088089083,
    0x19009000000019109118608608208700000018e08e00008a18e08908c28708700018a08e18918c28708700007102100018408418808818608608708e08a00000018808808209208c08600007f06305f05102300008c08809308b08f09108d092089083,
    0x18408400038618600028608600005a03300019109118c08c18808818508518408400038618600028608600006a03300019109118c08c18808818508518408400000018c08c00000018908918808818508518408418308318c08c09300000018908918808818508518408418308318c08c09300007c06c05c03c02c01c00008608308508809008d08708a,
    0x08f00018f00004a03300018308318f08f18c08c18808818408400000019109100000018808818c08c18608600000018708700000018e08e00000018408400000018c08c00000019209218708718808808c08600028c08c18900038c18c08900003c02100018908918608618508518408409318c08c00007c07407306305f05c03c03301c00008e08808408308208608509008b08d08a089087,
    0x38518500028508500004a03300018908918708719109118508518408400000018408400000018d08d08809208700000018c08c18608618908918308309300000018c08c00007c05c04303c01c00009208508408d08908308c09008608a,
    0x18e08e00000018508500000019109118f08f18808818e08e18508518b08b00038618600028608600004a03300018308318c08c18808818508518408400000018f08f18a08a18608618b08b18308318508500000018b08b00028408418318e18d08c00038c18c28608628408409208518400028c08c38618638418419218508400038418408308e08d18c00007c05c03c01c00019109108518a08a08e08700000018408400000018c08c00000018a08a00000019109118908918608618408409300007f07e07d07c07607506105c03c02601c00008509309108f08408b08a08608d089,
    0x18408400000018c08c00000019209218908918408418808818308300000018808800000018b08b18e08e08600000018508509000000018508509300038c18c18f00028c08c08f00005304a00018708718308318408418c08c18508509300000019109100000018b08b18708708608208e00007c05c03c02f02702601e01c01600700009208b08608308a08908808508e082091087,
    0x18408400000018808800000018708709200028c08c08f00038c18c18f00004a01300018508519309318d08d18408419109118c08c00000019309318608618908918308300000018c08c00007c06c06305c03c01c00008d08608408808508308f09108e08c08708a,
    0x18408400028908900038918900006600b00018d08d18808818508518408418208200000018808800000018208200000018e08e18d08d18a08a18808818708718208208600000019309300000019309318608618908918408418308318c08c00000018e08e18c08c18908918308318408400000019109100000018c08c00038718709209318a18200038228218208219008308800038228218208209018318800028708719219308a08200007006f06806700018308318208219109109308f00007c07006f06806706005c03c03201c00a00008d08908408608308808c09108e08a087,
    0x18408400000018e08e00000018508500028c08c38518500038c18c28508500004a01300018b08b19209218c08c18408419109118808800000018b08b00000018b08b08e00000018508518208209208808700000018c08c00038c18c08600028c08c18600003302a00018808818508518408418c08c18308309300000019209208e18a08a08608200007c05f05e05c05604704303c01c00700009108808508209208908708608d08c08b09008a083,
    0x18c08c00000019109100000018708718908908c08600038428418408400038918908c08318400028908918c18308400038428418408400007c05c03c01c00018f08f18d08d18908918a08a08c08700018600008600006a03300018708718508518308318408418c08c00000019109100000018b08b18708708600000018e08e18708708608200000018408400000018e08e18908918808818408418308309300000018308300000018c08c18808818a08a08608208e00007c07207106105c05405304703c01c01600700009209008d08908608208508b08e09108a088083,
    0x18408400028c08c00038c18c00004a01300018508519309319109118408418d08d18c08c00028c08c00038c18c00002a01300018508519309319109118408418d08d18c08c00000018c08c00007c05c03c01c00008709008d08608308a,
    0x18e08e00008f00018f00006a01300018308318908918808818508518408400000018608608e00000018708709200000019309318608618308318c08c18908900000018a08a00000018408400000018c08c00007f07c06706305c04703c01c00009308e08d08808508908608b09008c08a087083,
    0x38518500028508500006a01300018308318908918808818508518408400000018c08c00000018408400000018e08e18908918808818408418308309300007c05c03c01c00009209109008508f08808708908608d08308a,
    0x38518500028508500006a01300018308318908918808818508518408400000019309319009018d08d18c08c18908900000018708708800000019309318e08e00000018408400000018c08c00007c05c04b03f03c01c00009209108808209008f08908b08708608d08a083,
    0x18408400000018708700000018c08c00008f00018f00006a05300018308318908918808818508518408400000019109118408418308318908918608609300007c06305c03c01c00009108f08e09008708c08308d08908608a,
    0x19309318e08e18808818608600000018408400000019309318608618908918308300000018308300038518500028508500006a05300018308318d08d18c08c18508518408400000019209200000019209218d08d18908918308319109108408f00000018c08c00007f07c05c05a03c02c02a01c00009309108e08808508408308608b08909008708d08a,
    0x18908918608618508518308318408400000018408400000018308300000019309300000018408400000018c08c00000018e08e18908918308318408409300000018f08f18b08b08408309100007c07a07206005c03c01c01200009108608408e08308b08809208f08708908d08a,
    0x18708700000018808800000018c08c08800000018e08e00000018208209319009008518308300007305c05304f02600009108509008b08409208e08c08608308a089,
    0x18608600000018808818d08d18608600000018808800000018708700000018508518f08f18808800000018c08c00000018308300000018708708808c00007707303c03302f01c01a01300008e08608508a08409008c08908b087083,
    0x18808800000018708700000018e08e00000018708708800000018f08f18808800000018c08c08800000018a08a18608600000018608600000018c08c08818708718608600007c07306f06b05c05b05303703300008f08e09108508a08c08409208608b089083,
    0x18908918c08c08700038818808c18400028808818c08400004c02c00018f08f18e08e18908918a08a08c08600000018208200000018b08b00000018b08b08500000018308300000018808800007106105805705601600f00009208509108608408c08b08908a08e088083,
    0x18b08b00000018e08e00000019309319109119209218908918208218a08a18308308500000019309318f08f00000018408408f00000018908918608618d08d18c08c18308309300007506f05603c03a01c00009209108808508708408b08609008908c08a083,
    0x18208218608609208700000019209218d08d08f09118308308b08700006303100008c08508408f08e08608d08308908a,
    0x18f08f18b08b18708718608618308308500000018308300000018308300000018808800007607205604f00008c08509108b08708408d08809208908308e08a,
    0x18608608e00000018808818d08d18708718608600000018808800000018f08f08500000018808818f08f08500000018808800000018408400000018f08f18308318b08b08e18c08c08700000018c08c00000018908908d00006706303f03e03d03c03a03101c00b00008f08e08d08808508209308a08409008708608c08b089083,
    0x18308300000018408400000018808808d00000018708700000018808800000018e08e18208209300029109108f18a18500039119118f08a08500006a06600018e08e18908918308318b08b09008f08500005203c03b03301c00f00d00009008d08f08a08508e08808c08709108b083,
    0x28608600038618600007100f00018b08b18708718d08d18808818608600000019209200000018308300000018408400000018408418808800000018908908d08800007f07c05203c01c01b00009008e08908508808f08a09108b08c087083,
    0x18408400000018608618208219309300000019309300000018f08f00000019109100000019009018d08d18408400000018c08c00000018c08c09308f00005c04f03002e02601c00c00a00008808608408e08309108a08f08b08c087,
    0x18c08c18708718d08d18608600000018608600000018708709200000018808800007f07707302f00009308a08609209108908d08c08709008b083,
    0x18c08c18908918a08a08600038818808c08318400028808818c18308400004c01c00018308318f08f18a08a18908908c08700000018808808c08700000018808808d08c00000018808809300007105104301b00f00008f08c08608e08d08808a09009108b083,
    0x18708700000018908918c08c08700000019109118608608208700028f08f19000038f18f09000006c05c00018308318f08f18908918b08b08c08600000018d08d00007b07106303101f00009008f08c08808d08908708608e09108b083,
    0x08708609309008c08a089083,
    0x19209218e08e18508518708718808800000019209218e08e18508518708718808800005f03f00008a08908609008c08b087083,
    0x18608600000018708709200000018908908d08c08800007707300b00009208e08b08709008d08609308f08c08a089083,
    0x18e08e00000018508518f08f00000018708708800000018e08e18508519309300007f07d04b01f00009108a08809309008f08909208608c08b083,
    0x18608600000018708709200000019109109200000018808800000018c08c18408418808809300000018708708800003703302401c00c00b00008f08808608d08b09008408c09108708a089083,
    0x18808800008200018200003101000018808819009018f08f18e08e18208200000018e08e00000018f08f00028f08f08b00038f18f18b00002a01600018d08d18b08b18a08a18408408518f08f00000019209200000019209218f08f18408400000018c08c18b08b18308319309308f08400000018c08c00005f04003f03e03d03c01c01a00c00009309108e08908808408608a08709008c08b083,
    0x18c08c00000019209218408408818a08a08e08700006b05100009109308f08608d08908a083,
    0x19109118908908518a08a08600000018808800000018c08c00000019309300000018f08f09300007104f02c02000c00009208608a08708e08d08809108408f08b083,
    0x18208219009000000019309318f08f18808800000018d08d09300000018208208509008f09300000018c08c09318408408518b08b08f00000018308308400003c02c00f00e00d00a00008a08708209208808f08408e08908609108d08b083,
    0x19009018408418608618a08a18908918808808700000018e08e00000018608600007306f02f00009008e08b08708408f09208d08a08c088089083,
    0x19009000000018408400000018b08b18808818f08f08500003e03a03500008409308d08a08f08808308c089,
    0x18e08e00007f00009008709208f08d08b08c089088083,
    0x18b08b09000000009018508518408409300000018308308400001e00e00a00009109008609308c08b08f08908809208408d083,
    0x18508500000018b08b00000018f08f18508518308319009018408400038b18b18700028b08b08700007d01100018508518b08b18a08a18808818608608e00000018808808e00000018408400000018a08a00000018808809200000018208209318608600000018908909318208208c08600007e07d06e06d06704c02702400c00b00009309008308208f08d08408808c08608a089,
    0x18508500000018f08f18b08b18a08a18608618508508e00000018e08e00000018608608e00000019109100000018208218608600000019009018f08f18b08b18408418308318508500000018b08b00000018308300000018b08b18508509108408300007e07d07006f06c04c03e03d03a00a00009309108308408f08608c08808708b08d089,
    0x18508500028b08b08700038b18b18700004103d00018708718608618e08e18508518b08b18a08a00000018308300000018908908300000018e08e19309319009018f08f18b08b00000018b08b00007e07d07a04a03e03d00009309108509008808408708a08608b08908d,
    0x19109100000018408418308300000018308300000018308318408409300000018408418308309318c08c08b00000008308400007a06e05a00e00d00a00009309108608508f08b08408708309208808d,
    0x18808800000019009018708708508e00000018608618808808e00028608609018b08f00038618619008b18f00007d03f00018908918b08b18608609218408408e08808700000018c08c00006f06504704302c00009308f08a08808c08708e08609008b084089,
    0x18808800000018b08b00000018c08c18308309300000008818308309308608d00000018508518c08c09309108f08300003f03500c00b00a00009308f08a08708509008d08b084089,
    0x18908918808818508518708718608600000019109100000018208200000018808800000018a08a00000018d08d09300007c07a07006f06e00f00008a08e08509309209108308f08d08b089084,
    0x18608608e00000018b08b00000018208208509309108f08300006703d00a00009209008e08b08d09308f08308a08808c089084,
    0x18e08e00000018c08c00007705400009008e09308b08308c08f08808a084089,
    0x18708700000018908900007b03900009208308f08e08408808c08908a,
    0x18c08c08700000018208200000019009018608618708718208218e08e18b08b00000019109100038518509200028508519200006400a00018208219109118c08c18908918808808700000018808800000018b08b00000018a08a08f18908900000018a08a08f18308308d08900000018c08c08600007307006f06c06b05303d01d01901700008f08e08a08709008408b08c08d089088083,
    0x18c08c00000018908900000018608600006305903700008b08409008f08809308d08608c08a089083,
    0x18508500000019109100000018f08f00028408419018c08d09300028408409008c18d19300000e00200018808818408409318d08d08f08508b00007e07a06e00d00008508e09308f09108b08908d08309208c084,
    0x18c08c19309309008300000018c08c19309309008300001200a00008808f09308b08408d089,
    0x18608600000018908900000018f08f08500000018408418308300000018408418808818308300000018908908608d00000018b08b08409008300000019309318e08e18b08b18f08f08509000007705202e02a01401301200e00009108508e08b08309308f08808408a08c089,
    0x18e08e00000018608600000018d08d00000018a08a18508518308318808818c08c09200000019009008500000018308300000018b08b00007f07707305c02e02a02700008f09108708808c08d09308409008b089083,
    0x19009000000018308300000019009000000018308300002e02a01e01a00008708808409009308308d089,
    0x08229009018d00018239019008d00005900f00018808818a08a18608619309318208218b08b08e00000018908908608d00008229009018d00018239019008d00003900f00018808818a08a18608619309318208218b08b08e00000018908908608d00005704303702300008a08b08409308f08808908c083,
    0x08309308f08a08808408d089,
    0x29009018d00039019008d00007900f00018f08f18d08d18808818608608e00007700009008509108d08809308f08408b08908c083,
    0x18f08f00000018308300000018808818708700000019309318608618308308c08d00005e05a05304300009008f08709308408308808c08d08a089,
    0x08708300018718300006103e00018f08f18708718408418308308500000018308300008f18d28608600018f08d38618600007904f00018c08c18d08d18b08b18608608e00005e05a03700009008808508e08c08608309308f08408b08d089,
    0x18708718508500000018a08a00007a06e00008608508309308f08908408b08d,
    0x18608600000019109118c08c18808818308318208219009000000018c08c00007f04c04b00008d09308e08b08f08408908808c08a083,
    0x18608600000019109118c08c18808818308318208218608609200000018708708800003f02c00b00009108d08b08f08508408a08908808c087,
    0x18908918408418508518708718608600000018908918808818708718308319009000000018408418308300000018308300000019209218308318a08a09108f00000018b08b09018f08f08208500000018e08e08f09300007c07a06e05a02201600600008908509208a08608e08708408308f09308b08d08c,
    0x18708700000018d08d00007b01f00008e08909108f08708d09008c08808b083,
    0x18908908700000019109100000018408408208f09008509300007903400600009108e08708608408f09309008c08808d08b083,
    0x18e08e00000019109118708708218608600007f07300009008b08c08808f09308d089083,
    0x18808818708718608618208208e00000019209219109108200003f03400009108f08609308b09208408808c08d089083,
    0x18908900000018a08a18308308208f09009300007100600009108b08f08908808608409308308d,
    0x08709309008f08c08b084083,
    0x08608908f09308408308d,
    0x18f08f18308308a08808900000018f08f18308308a08808900006105100008f09309208408308d,
    0x19309318d08d18808818708718608600000018708700000019109100000018a08a00000019009008200000018c08c00000019209218608619009018c08c18b08b08200000018b08b00000018b08b09000000018408418308308209008f00000008308400007f07b05a05603c03b03002f02e02602200009308b08608508e08a08409108309208c08808d089,
    0x19109100000018f08f00000018308318408400000018308308518408400000018308308518408400000008308400000019109100000018f08f00000018308318408400000018308308518408400000018308308518408400000008308400005a05605204a04604203a03603202a02602200008709008408309308f08b08d] = some [] := by
  decide +kernel

-- p = 37, a1 = 3, a2 in [5, 5], 66 certified tuples
theorem c5 : mainCheck2 37 3 5 1
    [0x18708700000018708700000018e08e00000018a08a00000018e08e00000018a08a00000018908908818608608c00000018908908818608608c00007b07705b05905705500b00700009308d08708f08b08908e08a086083,
    0x18e08e00000018e08e00000018708700000018708700005b05704b04700009008e08d08308908b08708208a,
    0x19109118208208700000019109118208208700029109100029109100007a02a00019309318808818608608708e08a00029109100029109100007a03200019309318808818608608708e08a00000018608600000018608600007306b05104903302b00009308d08b08c08608908f083,
    0x18608600000019309318d08d00000018608618908908800000018208209200000018e08e00000018e08e00000018508500007b05f04704303b01f01600008f08c08908808509108e08a087082,
    0x18e08e00000018708700000018e08e00000018508508400000018508518f08f08418308300000018208209200000018c08c09300000018608600000018e08e09318c08c00000018c08c18a08a18708718908908408b00007b06b05f05605204303f03b01f01900009309208f08e08308d09008608c08808508708a089082,
    0x19109100000018608600000018508518408419009018a08a18308309100000019009018708718308318908918c08c18408400000019309318c08c00000018b08b09100000008209200000018e08e00000018e08e00007c07b06a06005f05a04303b01f00009108f08608e08308209208708d08b08808508a089,
    0x18d08d00000018608600000018c08c00028608608918508219200028608618908518209200006104300018b08b18a08a08d09218208208800007f07b05f02300008d08309208608c08808e08508f08708a082,
    0x19009000000018708700000019309300000018d08d00000018908918608608d08800000018508500000018308308609200000018c08c09300007006b06003f02702602301f00009308d09008b08808308e08609208c08f08208708a085,
    0x18e08e18808818d08d18908918c08c18708700000018708700000018b08b08e00028708709218a00028708719208a00006302100018b08b18a08a08709218208208800000018c08c00000018a08a00000018d08d18c08c09300007f06f04b04303f03901f00008b08509308f08e08808d08c08708908308608a082,
    0x18c08c00000019109100000018b08b00000019309300000019109100000018b08b00029209208308218600029209218318208600006102300018b08b18a08a18808808709208200000018d08d00000018308309108e08b00007f07a07906005c05b04303f01900008708c08609308d08508f08b08208e08a088083,
    0x19309300000019309318e08e00000018d08d00000019309318e08e00000018508508818208209200000018c08c09300006005f04f03f02301f00008809009308f08d08208908a08c086083,
    0x19309300000018a08a00000019309300000018c08c00000018808818508518308308608209200000018408409300000018608608c00000018308309308400000018308318f08f08408900006005904003f02301f01701601500008c08808209308708b08508f08908d08608a083,
    0x19309300000018e08e08700007e02900009008608308809108b08509208908708e08a082,
    0x18b08b09100000018b08b08700000018a08a00000018e08e08708b00000018f08f18908918208218608608800006a06303902900700008c08b08508608408709208308a08e089,
    0x18208200000018e08e18a08a08600000018808818608608d00000018408419009018808800000018708700000018708700005405303b02f01b00f00009008f08608308c08a08908208e08b087,
    0x19009000000018808818d08d00000019009000000019009018808800000019309300000018708700000018708700000018e08e18708700000008e08700000019209218208208808c08600007e07b07006f06005b04f04d04901300008809108f08708c08a08308609208e08908b085,
    0x18b08b00000019309300000019009000008d00018d00005001500019009018808818708718208219309300000018708700000019009018408418b08b18a08a18308309100000018708700000018c08c18808818208208600000019309318308318908908d08608a00000018608618a08a18708700000018408409318808818708700038418418a08719000038218229009008408300028208239019018418300028408408a18709000006005e05c05a00018708718408418f08f08800006906005e05c05b05a04f03303101b00f00700008d08f08c08608408209208e08a08708b089083,
    0x19109100000018708700000018708700000019309300000018f08f00000018a08a00000018e08e00000018b08b08708e08a00018628c08c18b08318d00008628c08c08b18308d00001500700018908918708718208208808c08600007c07b06f06005e05b04f04901300009108d09309208c08f08808e08a08608508b089083,
    0x19109100000018b08b08700000018208200000018b08b08718608600000018a08a00000018308309108b00007a07905405303901900008f08c09308b08908508608a08e088083,
    0x18708700000018e08e08700000019309300000018d08d00000018a08a00000018608600000018908908d08709118308308b00000018608608c00007f06b06005f05903301900700009308708408f08d08b08808508e08c08908a086083,
    0x18d08d18408418508518a08a18808818708700000018808800006005800008c08809309108508b08f08d089086083,
    0x19109100000019309318808818708718608608d00000018708700000018708700005a03f03b02f00008d08508c08809308a08209108f08e08708b083,
    0x19109100000019009000000018408419309308d00000018c08c09300007a06001f00f00009008608508208e08808909308708f08c08b083,
    0x18c08c18608618708718208200000018708700000019109100000019109118208218508518d08d18808818408400000018408409000000018b08b00000018808808209208c08600000018908908800000018308308400000018f08f08408d08808900007c07b07a06003e03a02301701601500009208d08208808708c08908509308f08b08e08a083,
    0x18708700000018b08b00000019309318708708d00005f04b01f00008c08d08a08f09109308e08b088083,
    0x18708700000018e08e00000018d08d00000019209218608618c08c18408418b08b00000018608608c00000018608618508508408f08900000018908918808808708c08600007f06b05f03d01701501300008c08708f08d08908809309108e08b083,
    0x18e08e18808818208219009000000018d08d00000018608609200006f04f03300008c08b08809308f08d08a089086083,
    0x18708700000018c08c00000018408409308d00000019009018408408d18608608808c00007b02f00f00700009209108e08708d08909308c08b08f083,
    0x18418f08c18900008408f18c08900002700500018908908718808808208c08600018418f08c18900008408f18c08900001700500018908908718808808208c08600002301300008b09308a08d08908f083,
    0x18d08d18c08c18808818708700000018d08d00000018a08a18908900000018908908800000018508518408408f08808900000018d08d18c08c18808818708700000018d08d00000018a08a18908900000018908908800000018508518408408f08808900005f04f04d04704503f02f02d02702500008a09308c08908f08d08b086083,
    0x19009000000018708700000018d08d00000018608608c00000018f08f18a08a19109118708718208200000019309300007f07b06f05304003000008e08f08b09308c08808508d08a089086083,
    0x19009000000019309300000019309318e08e18b08b18308318408409009100000018d08d09308400000018b08b18508518308308409308d00008d09300018b19108308908400008b09118318918400018d19300000e00d00600500018208209018a08a18308308400000018f08f18308318b08b18908918608608d08c00000018d08d09308418308308f00004003002a00e00d00a00700600009108808208c08e09308a08908608f08d08b083,
    0x08b08508808d09008708208a,
    0x18e08e00000018708700000018e08e00000018708700006b06305b05300008e08d08509008a08908b087082,
    0x18408400000018b08b09100000018208209208e08700006e06a04300009108b08908409208d08508c08808709008208a,
    0x18e08e00000018708700000018408400000019209218408418308300000018b08b00000018b08b08e08700000019309318808818e08e00000018a08a00007b07306e06a06906104f03300009308508409008608d08a08708b089082,
    0x19009000000018e08e00000018508500003601b00e00008a08809108908609208509008e08b087082,
    0x19309318e08e18908918608618808800000018408419209208800000018708709200000018908908418508500006f06706300e00009008d08e08c08908808509108708208a,
    0x19309300000018808818c08c08600000018408418908918708718508518208200000018508519009008400000018f08f18e08e09309100000019109108f08408509000006005b05000e00a00600008f08408808508209108b08e08a087,
    0x18e08e00000018e08e18608618708708800000018308309100000018508500000018b08b09100000018b08b08e00005b05305204e04a04300008e08c08509208908d08608708308b08a090082,
    0x18d08d18908918b08b18a08a18208208700000018308309100000018308309300000018e08e00000018b08b09108300006105201e01b01900009208f08308208909108508808e08b08a,
    0x18508508400000018f08f18b08b08418308300038e18e18708600028e08e08718600007b03300018a08a18c08c18708718908908408b00000018508508400000018f08f18b08b08418308300038e18e18708600028e08e08718600007b05300018a08a18c08c18708718908908408b00004e04a04902e02a02900008b08708d08309008208a,
    0x19109100000018608600000018808818d08d00038518500028508500006600b00018308318908918808818508518408400000018208209208e00000018a08a00007c07b07307006305200009308d08408208e08c09008308908a08b087,
    0x18b08b18308318908918808818508518408400000018408400000018b08b09100000018e08e00007006e06a02f00009108509208908808208b08709008d08308a,
    0x18b08b18308318908918808818508518408400000018e08e00000018408400000018f08f18408409100000018708708800000019009018208218708708800000018608600000018d08d08818708700007006f06e06a06704703b03300008e08908808509208d09008208708308b08a,
    0x18408400000018708708e00000019309318c08c00000018408419309318808800007006305002f00009008e08308d08c08808209108508908708a,
    0x08c00018c00007400900019109118608618208218408418308300000018608600000018808818508518a08a18708718208200000018708700000018408400000018508508400000018b08b09100000019009000007c07b07407307002e02a02600009309208e08808408508208908d08709008b08a,
    0x19109118308300000019309300000018c08c18808818708718308308600000018408400000009309118f08f18e08e18b08b08408300007206005b05000a00008f08508408308209209108c08908808708e08b08a,
    0x18508500000018308300005603e00008908709208808308509108608b08a08e,
    0x19309318b08b18908918708718808800000018408400000018408419209208800000008f09108500000018e08e08700007707606705205100009109008b08408309208508e08808908c08708208a,
    0x18308300000018408400000018a08a00000019109108f08500000018208209308508f09100000018c08c18708718b08b08f08508409000007e07605901601200600009208408908808509108a08708e,
    0x18b08b08700000018b08b09108500000018b08b09108300000019009018508518308300028b08b09108e18200038b18b19118e08200005c05300019009018e08e18608618a08a09108300007105201900e00a00009209108f08b08908508408608808a08e,
    0x18208209208700000018708718208219009008518308300028e08e18a08718600038e18e08a18708600007b02b00018a08a18c08c18908918208208708b00000018e08e08708b00000018e08e08800006305205103102700008c08708509208e08409008d08308908a,
    0x18308300000018708718308308500000018a08a00007a07205900009108508409208808708908b08a08e,
    0x18408418308309308f00000018f08f18208208608818708708c00000e00b00008d08a08508608309008208708e08b,
    0x19309300000018e08e00005004b00008f08508709108608a08e08308b,
    0x18608600000019209200000019209218808800000019109100000018e08e00000019309319009018408418b08b18708708800007b07807706c06b03700008f08408209008e08608308c08908a08b087,
    0x18808800009008900019018900007900f00019209218a08a18908918708708800000018408400000018708700000018e08e18708700000008e08700000018d08d00000018608600000018408419209208800000018c08c08818708718608600007807707606706506103f03b03702b00008e08508409209108c08908208708308b08a,
    0x19309300000018708700000019009018408418208208500000018608618f08f09208508209100000019109108f08508409000005004b02602200600008508308208c08609008a08708e08b,
    0x19309318d08d18308318908918708718208200000018f08f00000018708700000019109118c08c18708718508519009018208200000019109108f09000000018a08a18508508208f09100000019109108f09008408500007006e06b02802602200600009308c08f08508608309108708a08e08b,
    0x18308309100000018408418f08f18808818708700000018308309308f00000018308309308800028308309308b19000038318319318b09000005004a00018b08b18208218908918408409308800002a01700e00b00700009308d08508f08a08308908208708e08b,
    0x18808800000019109118808808f00000018e08e00005004e04b00009308f08908508709108a08e08308b,
    0x18608600000018208209200000018b08b00000018e08e00000018308300000018408418f08f18708708800028308309319008c00038318319309018c00005004a00018a08a18208208d18908918408408c09308800007b07307103b02a01700700009208d09309008e08c08708408b08908a083,
    0x18708700000018e08e08800000018908900000018b08b08708e00000018608600000018e08e08818d08d00007705705505103b01b00008e08709108509208408d08b08908a083,
    0x18808800000019309318308308800000018408419309318708708800000018f08f00038518518200028508508200007006a00018b08b18508518408408d18e08e08c09308800005004b04701e00700009308c08508208f08308808408a08708e08b,
    0x18808800000018f08f00000018a08a00000018d08d18308318908918808818f08f18e08e00000018d08d09300000018408418308309308d00000008f18308309008508400007006e06b02800e00d00600009308808f08508408309108708a08e08b] = some [] := by
  decide +kernel

-- p = 37, a1 = 3, a2 in [6, 18], 95 certified tuples
theorem c6 : mainCheck2 37 3 6 13
    [0x19109100000018808818408418608618208219109118b08b08700000019109100000018808818408418608618208219109118b08b08700000018608600000018608600007c07b07807702b02700008e08d08b08708a08608f08c088089083,
    0x18c08c00000018c08c00002b02700008d08b08709208c08908f083,
    0x19009018208200000019009018208200000019209200000018c08c00000019209200000018c08c00000018d08d09308400000018d08d18308309308400000018d08d18308309308400003c03801c01b01801700e00a00600009308d08b08808c08608908f083,
    0x18f08f18a08a18e08e18708718208200000018c08c18608618508518308300000019209218208219309300000018608600000018908909118308308b00000018f08f08308900000018908918608618508508408300007003c03002f01d01900a00009208b08e08708509008f08d08608308c08908a088,
    0x19209218208200000018608600000018408400000018308300000019309318308318d08d18a08a08608900004003f02e01a01900009008509208608708d08808908c08b08f083,
    0x19109100000018408400000018808818d08d18f08f18a08a08608308900000018508518408409109000000018308309308400000018308309308e09108408b00000018f08f18e08e18d08d18c08c09308408300028b08b08c09300008308400018318400028b08b18c19300000e00d00a00900018208218508518f08f09008400007e05e04901600e00d00a00600009008708609208c08908808508408b08308f08d,
    0x18d08d00028c08c28708700038c18c38718700007d00100018608618708718d08d18308318b08b18a08a00000018808800038818819200028808809200007b00300018f08f18d08d18c08c18908918808808300000019009000000019109100000018408400000018408409000000018808809018508508708e08a00000018f08f08309218208208500007f07d07b07906e05e05602602502200009108b08a08508609208e08708c08808408f089082,
    0x18e08e18808818c08c18708700000019009000000018e08e08700000018a08a00007006806702e00009208708208b08608308c08808e08f084089,
    0x19109100000018708718b08b00000019009000000018a08a09109018508518e08e08700000019309318308308d00007e07306e04503d00009008b08509208c08608708408308808e08a089,
    0x19309308d00000018708700000018608618808818708700000018808808d18a08a18208208e08700003f03702700700009108b08309208f08e08208808908c08708a085,
    0x18708700000019209219009018b08b18908918208208700000018e08e18808818708718208200000018e08e08700000018d08d00000018a08a00000019109119309300000018a08a00000008608c00007f07307006705f05d05004e00b00009208d08708508f08b08308e08a08c086088089084,
    0x19209219009018a08a18308300000018b08b00000018c08c08a08e08700007e02701500008d08a08e08808c08508708208f08b089,
    0x38518500028508500005800900018408419009018808818c08c18708700000019009000000019309300000019009018a08a18b08b18408409100006005e05004e00009208c08708508b08308208808d08f084089,
    0x19109100000018b08b18408419009018d08d00000019009000000019009000000018708700000019309300000019009018408418f08f18a08a18508509100000018e08e18208209008b08700007e06005e05805705004e04500009008d08708b08a08e08308c08808508408f089,
    0x08400018400005102c00018908918608618408418308318208200000018608600000018308300028608600038618600005302b00018b08b18a08a18908918308308d18608600000018808818608608d00000018c08c00000018d08d00000019209200000018e08e18608608d00000018708700007c07b07a07905f04f04003803701700008e08d08f08808a08c08b087089085,
    0x18708700000019309318408419009018808818708718208200000019009000000019109100000018a08a09100000019309300000018c08c00000018508518408418308309119009000000018608618c08c09308d00000019209218308308d08808608c00007707006e06005e03002f02e00f00b00008708609208d08408c08808508f08b089083,
    0x19109100000018908900000019109100000019309300000018f08f09100000018b08b09109000000018d08d09300000019209218308308d08608c00000009018508509318308308400007e06504003002e01600e00b00600009308309209108608e08808508408f08d08b089,
    0x18708700000019109108700000018708700000019109108700000018408400000018e08e18908908718a08a18408408d08b00000018408400000018e08e18908908718a08a18408408d08b00007807707006f01601500e00d00008f08d08309008a08908e08808c086084,
    0x19109118208218908918a08a18808808700000018708700000018f08f09100000018908900000019209200000018c08c00000018408400007b07804e04d03803701600009308e08b08a08808d08308c08f089086084,
    0x18708700000019009000000018a08a00000018b08b00000018608600000018408409000000019309318308308d08b00000018f08f08308900007f07804d03e03b03601d01900009008b08d08708508f09208308908408e08808608c08a,
    0x18c08c18608608700000019109100009200019200006800a00018608618208219109118e08e18b08b08700000018208200028208229109108c00038218239119118c00006700d00018908918608619109108718208218808800000018a08a00038618618400028608608400002c01700019109119009018608618b08b18508518408400000018b08b00000019309318408408d00000018c08c18608608d00000018308308f08900000008608c00007707006f06c06b05703e03d01d01b01901300008f08d08409308c09008a08e085089088083,
    0x19009018e08e08700000018f08f09100000018e08e18b08b08700000018e08e18b08b18608618408419209208700006705e05d03700008e08709008f08d08808c08608a089083,
    0x18708700000019109118708718208218908918608600000018b08b00000018c08c00000018908909108d09318308308b00007f07b02e02700d00009008e08a08509308f09208d08b08408908c088083,
    0x08608c00000008608c00002301300008b09308f08e08d08a088089083,
    0x29109118f00039119108f00007702d00018f08f19009018a08a18208218808818b08b18608608700000018c08c18608608700000018a08a18908900000018308308f08900029109118f00039119108f00007704d00018f08f19009018a08a18208218808818b08b18608608700000018c08c18608608700000018a08a18908900000018308308f08900005b05704d04903b03702d02900008f08e08a09308908508b08808d08408c086083,
    0x18708700000018e08e00000018708718208200038518500028508500003d01c00018608618808818408419109119309300000019209200000018608600000018408418808809308e08d00007f07703802801801700700009008e08f08b08708208d08c08808308a089086,
    0x18708700000018208200000018a08a18908918808818608618208208700000018508500000018908900000019009000000018d08d09300000018408418308309308d08b00000019209209018508518308308400007e07c07b07a06d03800e00d00600009108a08708509208e09008808d08408f08908308608c,
    0x28308300038318300004503400019309319109118e08e18d08d18208200000019109100000019009018708719309318b08b18408400000018408400000019209219009000000018608608d00007807605805603e01700008d08908808208708e09308508608308f08c08b,
    0x19109118508509000002e00008508c09308b08808d08408908f083,
    0x18708700000018f08f09100000018308318408400000018d08d09308400007e02600e00600009308c08808508b08308608d08408f089,
    0x19009000000019109119009000000019209219009000000018b08b00000018408409000000018808808d18a08a08608900007003e03002f02e01900009008d08e08708908b08809308c08408f083,
    0x18308300000018b08b08d18608600000018908918508519109118d08d18208200000019109100000018e08e19109108200000019209200000018608608d00000018808818708700005a05904003803402001f00f00009309208d08a08908b08708808f08608c085,
    0x19009000000018408400000018d08d18a08a08308808900000019009000000018f08f09009100000018b08b09000000018c08c00000018308308400000018b08b18508518d08d08409300007e05e04904002601e01400e00600008d08408a09008808608509308e08b08308f08c,
    0x18708700000018a08a00000018b08b00000018c08c08600000018f08f18508508608d08a08900000018408409208d08608c00007f05f02701b01900b00009108a08f08e08d09308c08b088083,
    0x18c08c08600000018808818d08d08608a08900000019009000000019109119009018408400000018d08d19309308400028208200028208200007c07200018308318908909208608c00000018208209118b08b18308308409300004b04903801e00e00b00600008608f08e08409108808c08d09308b083,
    0x18708718e08e00007700009009308d08b08c08808908f083,
    0x18f08f09100000018b08b18508508400000018d08d09300002e00e00600009109008808409308c08b08f08a08908608d083,
    0x18608618d08d18708700000018608618d08d18708700003702f00008d09308c08b08908f083,
    0x18d08d18408418308309208608c00000018d08d18408418308309208608c00002301300008b09308d08908f083,
    0x19109118708700000018d08d18808808a08900000019109118708700000018d08d18808808a08900005f04903f02900008908d09308c08b08f083,
    0x18e08e00000019209218608608200000018708700000018b08b00000018208200028a08a08400038a18a18400003501c00019309319209218d08d18a08a19109100000009118508509018408400007f07b07705704003001600009008b08a08709208f08c08408d089088083,
    0x18208200000018b08b09000000019209219009018508518408400000018308309308400004001600e00600008908608e08d08809308b08c08408f083,
    0x18b08b09018508518408400000018d08d18b08b09208608c00000018b08b09018508518408400000018d08d18b08b09208608c00000018308309308400001601300e00b00600008b09308808608908408d08f083,
    0x18308318f08f08a08808900000018308318f08f08a08808900000018e08e19309309109018408400000018e08e19309309109018408400000018308309308400006105102601600600008f08808408608c09308b08d083,
    0x18708700000019209218c08c18808818708718608608200000019109100000018208200000018e08e00000018c08c00000018308308400000018d08d19309308208f08408300000018a08a18d08d18e08e09108409300007f07b05e04003f02c02602200600009209109008208e08808509308b08308a08d08c08f086089,
    0x19009000000019009019109118408400000018f08f00000018508518408400000018308308400000018e08e18d08d19309308218f08f08408300000019009000000019009019109118408400000018f08f00000018508518408400000018308308400000018e08e18d08d19309308218f08f08408300000018d08d09300005e05605204e04604203e03603202e02602200600008908608f08808309308d08c08b,
    0x18508500000018408400000018408409100000018608618808808e00028a08a08818700038a18a18808700007903b00018908918f08f18608609218208208e08808700000018a08a00000018908900007606605604704302a01600009209108d08b08708808408608908a090082,
    0x18708708800000018508519009018908918708700000019309300000018e08e18608618208218708708809200000018f08f00000018508518408419009000000018208208509209000000018f08f09309100007307105003301a01601200600008a08808609008408e08708208508d08f08b,
    0x18508500000019109100000019109118e08e00000018d08d18808818608618b08b18908908e00000018308300000018408400007607006806703e03600008f08c08608d08508408a08708209008b089,
    0x18308300000018408400029109100039119100006c00500018f08f18608618208218408418308300000018508518408400000018b08b09108400000019009000007e07607003602601a00009208808608208708409008a08f08d08b089,
    0x19309300000018d08d18b08b18c08c18808818a08a18408408300000018908908400005001e00600009108a08208808708508d08f08408b089,
    0x18608618308300000018508500000018608600000019109100000018508500000018b08b19009009100000008508209209000000019009018b08b08318e08e09309108400007a07207006e06602602200600009208d08908508f08809008c08b08708e08a,
    0x18608600000018708708800000018b08b19009008400000018b08b08418508508208f09000000018e08e18208208618708708809200000018e08e18f08f09309100007f05302602201300600009008908c08f08208808e09108708a085,
    0x18208200000018208218708719009018f08f18a08a18508500038718708c08200028708718c18200007801800019109119009018d08d08208808a08900000018c08c08600000018308309308608c00000018408408309300000018408408318b08b09308c00000018908918508509308308400007c07a06104f00f00e00d00600009108308209208e08708808f08408908a08508d08b,
    0x18a08a08800000018908900000018a08a08800000018908900000018e08e00000018d08d08818908908a00000018e08e00000018d08d08818908908a00006b06906706502b02902702500009309108e08f08908408508b,
    0x18d08d00000018708718608618d08d18308318a08a18908900000018a08a00000018408409219009000000019109108f00000018808800038818809300028808819300003f00300018f08f18c08c18d08d18b08b18808808300000019109108300000018b08b00000018408409218208208509000007f07d05605204a03f03d02e02a01200009208908408308608a09108508e09008b082,
    0x18808800009200019200004303f00018a08a18f08f18d08d18b08b18808800000018b08b00000018408409218e08e08800000018b08b00000018608618e08e08800000019009018408408500038818828808808600028608618d08800038618608d18800028808838818818600007f07d03f03d00018b08b18c08c18608618208208808e00000018d08d00000019009018608618d08d18a08a18908908300000018908900000018a08a18808818208209208509000007f07d07907106b06305204303f03d02a01200009208f08c08708608509108409008b08a089082,
    0x18808800009300019300007f00300018f08f18d08d18a08a18908918808808300000018808818608618508518408408300000018408400028908908200038918918200005901000018508518808818308318c08c18a08a18208200000018a08a00000018708718208208500000018d08d00028c08c09128708700038c18c19138718700007d04100019009018708718808808318d08d18b08b00000019109118f08f08500000018e08e09209000000008f09100007f07d06e06a05805605203f03d01a01200a00009208508208709108608408c08909008e08b,
    0x18908900000018d08d00000018a08a00000018608608c00000018e08e00000019009018508508300028b08b09118200038b18b19108200005004b00019009018908918608618408408f09108300006903f03d03703301600600009308c09108f08209008a08808e08b089084,
    0x18808818608609218208208700000018a08a08808e00028a08a08800038a18a18800003d01f00018908918f08f18608618408408808e00000018608608c08800000018a08a08300006303102301701600009309208809008c08a08208f08b084089,
    0x18808800000018a08a08300000018408400000018e08e08808a00000018d08d00000018f08f08318a08a00005805605205101f01d00009208808a08709008c08f08e08b089084,
    0x18508500000018308300000018908908d18808808300000019009019109118808808300028b08b18918818600038b18b08908808600006005b00018e08e18808819009018a08a08f09108300006a05e01d01600600009209108b08609008508f08308908808a08e,
    0x19009008300000018208208d09208c08608700000018808800005602301f00008f08908309208708208609108b08808e08a085,
    0x18708700000018808818708709200000018908900007b07303900008709209008308e08408808c08908a,
    0x18408400000018708700000018608609208800000018d08d18608609218208208e08700007a03b03302300009108b08408309208208808708908c08a,
    0x18308300000018508500000018708718408418308318508518208218a08a00000018908900000018f08f09100000018b08b08508209209000000019009018b08b08309108f00007e07a06605d02a02200a00009108309208509008b08808708908a08e,
    0x18608600000018808818608618208200000018508518708708200000018a08a18908908808618e08e08208700000019109108f00000018508518b08b08409000028d08d18c00028d08d08c00003f03800019009018a08a08509308f09100005f04804404302a02200a00008f09208908208808b09108508708e08a,
    0x19109100018f00008f00006800a00018808818508518608618208219109100000018208200000019009018e08e18b08b18908918208208700000018e08e00000018808800000018a08a18908918808800000018808800000019009009118308300000018908908f18308308d00000019109118b08b18808818408408f08d08900039019018918818200038228218208200038228218208200029009008908808200007006f06c06b00018808819009018508508300007006f06c06b05304f04d04804601d01900600008709008f08d08608508c08a08908808e08b084,
    0x18e08e08700000018908900000018a08a08808e00000018e08e08800000018d08d18608618508518408408300007305905101700600008709208e08d09008808c08b08908a084,
    0x18708700000019109100000018508500000018808800000018908900000018808800000018a08a00000018e08e08808a08900028408428308308f00028408428308318f00000a00600018808818608618408408309308d00007f07e07a06f06d06806606100d00008309108f08d08708509208c08a08908e08b084,
    0x28208200038218200004902800018508518308318c08c18a08a18608600000018a08a00000019009018e08e18708718508518208209200000018508500000018208209109308f00007006e06c06a00600008f08d08a08e08508708209008908b,
    0x18e08e18508509200000018608618d08d00000018b08b00000018b08b00000018f08f00000018e08e18708708500007907303903302e02a00008d08c08a08508709008208f08408b089,
    0x19309300000019309318f08f19109118e08e18c08c00000019009009218208208500000018f08f09100000018f08f00000018c08c18708708518408409000004803002a02200e00a00008c08a08708608209008e08508d08f08908b,
    0x18208200000018f08f00000019109118f08f18e08e18c08c00000018f08f19109109000000008f09100000019109118a08a09018408408500006806603002a02200a00009008e08a08308209108508608f08d08908b,
    0x18a08a00000018808808c00000018408409308f08300003f01f00600008e08c08a08808f08d08509108209308908408b,
    0x18c08c18a08a08508e18b08b08700000018608618a08a08c08800001900f00009309209008a08508d08f08b084089,
    0x19009018c08c08818908908a08300000019309300004904800008709108508d08f08408908b,
    0x18908918608618408418308318208200000018f08f00000018d08d08c00006806600f00009308e08309108508d08f08908408b,
    0x19109100000019309300000018508509100000018308300000018408409208618808818708700007604804602e01b00008d08c08908808a08f08309008708508e08b,
    0x18308300000019209218608618408418b08b18708718c08c00000018808800000019209218608600000018a08a08600000018908918708718308318608618508518208209200006e05b04f03803703400009108f08d08c09308a08809008e08908b087085,
    0x18c08c18708718508518208209200000018b08b00000018708700000018308300007b07905b02e00009309208e08709008808f08308c08408b08a089,
    0x18d08d00000018308300000018608618808809200000018708708800007f06e03b01b00009308f08d08308e08408208808b08c08a089087,
    0x18608618208200000019109118508518308300000018608609208208509100000018b08b09000000018f08f09100000019009009118f08f09218e08e08500006806603202201601200008d08908808608508408309008a08c08708f08e08b,
    0x18808800000018d08d19309319109119009018f08f00000019009018408418508508200000018b08b08409000000019109100000018e08e18508508209200000018a08a08509100006f03e03202201801401200009309109008f08d08908808608508e08a08c08b087,
    0x18208200000019109100000019109118a08a18908908208700000018f08f09109000018f09100028508508409000028508518419000008f19100003202201200200018808809118a08a18e08e08700000019209218e08e18b08b18408409009108f00000018f08f09009209108208500000018d08d18b08b18e08e18c08c08308f09300007807607103203102201200600008708608308f08908409108d09308a08508e08b,
    0x18808800000018808818908918a08a18708700000019109108f09000000018408408300000018b08b09008308400000019109108f18508509008400000018508518a08a09008f09100028608618818418200038618608808408200006005a00018708718208218b08b08808d08c09300007f07703202e02a02201200700008f08d08809208608208908e09109308c08a08b085,
    0x18a08a00000019209218e08e18808818608618208200000018a08a18f08f09100000008608d08c00000018308309300005f05805600f00700008c08a08908808708f08d09108508e09308308408b,
    0x18808800000019309300000019009009108f00000019009018208208f18408408309300006f02802600600008c08a08808708f08409309108e08508b,
    0x18708700000018e08e18708700000018908900028208200038218200006103800018e08e18a08a18808818608618208200000018a08a00000018a08a00029009018608408b28708718800039019008618418b28708708800004300b00018c08c08f18208208e18b08b08700000018d08d18608618708708800000008608d08c00007b07905905805705604900f00700009208d08808f08509009308c08408a08b089083,
    0x19109100000018808800000018f08f00000018908900000018a08a08800000018a08a18b08b08808708e00000018d08d00000018d08d09300007e07006e06906702900f00600009109008809308e08508f08309208a08408d08b089,
    0x18208200000018a08a00008409008b28708700018419018b28708700006300300019009018308318d08d08208808a08900000019309318308308800000018308309308608d08c00007006e06104700700009308309108e08508708f08c08408b,
    0x18208200000019209218f08f18908918608618308319109100000018908900000018208200000019209218f08f18908918608618308319109100000018908900007807607107006e06900009109308808508e08308b08d08f089084,
    0x18708718608608800028708700028708700007b01b00019109118d08d18308308808a08900000018708718608608800028708700028708700007b02b00019109118d08d18308308808a08900000018d08d00000018d08d00006706105705102701700009108f08e09308c08408508b,
    0x19209218c08c18808818708718608600000018708718608619109119009018f08f18308300000018708700000018808800000019009008200000018e08e00000018b08b09000000018408408300000018508509008f08308400000018308309308608c08d00007f07e07b07703c03b02a02602200700008f08c08608808309309208409108e08508a08b089,
    0x18e08e18d08d18908918708718308318808800000018f08f00000018908918408400000018408408300000018f08f18908908508308400000018e08e18d08d18908918708718308318808800000018f08f00000018908918408400000018408408300000018f08f18908908508308400005805605204604203803603202602200008709309108408508f08e08c08b] = some [] := by
  decide +kernel

-- p = 37, a1 = 4, a2 in [4, 9], 145 certified tuples
theorem c7 : mainCheck2 37 4 4 6
    [0x19109118308318408418208209318508500000019109118308318408418208209318508500002e02c00008609208909108408308a08c088087,
    0x18508518408400000018508518408400006e06c00008608a08d08709208808c083,
    0x18208218608600000018208218608600006606400008609208c08308a08d088,
    0x08a09208d08308c089,
    0x19309318908908208a08600000019309318908908208a08600004504300008b08708308d08908408c,
    0x18a08a18e08e00000018a08a18e08e00007d07b00009009209108708409308908d08c088083,
    0x18308300000018308300000019209200000019209200006a06604a04600008908808508309208608a087,
    0x19009018408409318b08b00000019009018408409318b08b00000018a08a00000018a08a00003b03701b01700008e08d08808a083092086082,
    0x19309300000019309300000018308300000018308300007c07802a02600008d08509108808608a087092083,
    0x38418428308300028408438318300002601400018f08f18e08e18608618b08b18508518a08a18c08c09300038418428308300028408438318300002600c00018f08f18e08e18608618b08b18508518a08a18c08c09300000018708708e08a00000018708708e08a00003702f01300b00008a08c088089086085087092082,
    0x18708718608608e18d08d08a00000018708718608608e18d08d08a00001300b00008d08c088083092089086082,
    0x19309318b08b00000019309318b08b00000018608618708708e08a00000018608618708708e08a00007406c01300b00008a08609208c08308d088,
    0x18308308418c08c09318508500000018308308418c08c09318508500002601600008308f09208608508808a087,
    0x19309319109118808818508508400000019209200000019309319109118808818508508400000019209200006606205605200008708508a08308608d088092082,
    0x19209200000019209200006205200008c08608309208508a08d088,
    0x18308300000018808800000018c08c18508518908908400007606601600008809108a086089085092082087,
    0x09208c38518500019218c28508500005001b00018708718208218308318508508400018b08a00008b18a00002c01600018c08c18b08b18a08a18608609300000018608600005603f03b00009308e08d08408708508a08308808c086089092082,
    0x19109100000019309318f08f18308319109118e08e18a08a18208200000019209200000018308300000018a08a09318808808c08608300007c06c05203603100008f08e08b08408d08c08508608908308a088092087,
    0x28308300038318300003600c00018e08e18308318908918508509300003f00008c08408308d08908808508a087086092082,
    0x09308c08508408908a08d083088092086082,
    0x19109118b08b00005c00008408c08608309208708a08d088,
    0x18708700000018608618e08e18a08a00000018c08c08808309200000018908908400000019309318908918208218608608408300000019209218808818d08d08400000018e08e00000018708708e08a00006906306105605204603f02300009308408d09208c086089085088091087082,
    0x18e08e00000018508518f08f18908918c08c18808800000018808819209208500000018a08a08508808709200000018708718608608e08a00000018408418b08b09300007f07706306102301f00008708508c08808408a08d089086082,
    0x18208219209208500000018808808518208208709200000019309300000018608618708708e08a00000018908908400000018608618508509318908908408300006306106002301601200009208f08b08c08708408608a08908d088,
    0x19208600009218600007902e00018e08e18808818508508418308300000018d08d18a08a18c08c18308318808818208218508500019208600009218600007904e00018e08e18808818508508418308300000018d08d18a08a18c08c18308318808818208218508500005604603602600009208608308808c08f08508a087,
    0x08d18a08a08618308309200000018c08c00000018e08e09300006105601f00009309008c08308a086092089091085088087082,
    0x09208f00019218f00004e03900018808818608618508518308308400000018808800028e08e18928308300038e18e08938318300005604c00018a08a18908918608618e08e09300007606601f00008e08408309309208508908608a08808c087082,
    0x19209218208208600000018208208618308309200000018508500000019209208208608e08a00000018c08c00006306105804301600009108908608f08408a08308c088087,
    0x18b08b00000019109100000018308300000018508518208209000000019009000028308300038318300005600c00018e08e18c08c18608618508519309300000018f08f18c08c08418308300007c07a07206c06005f01600008e08409108908508d09208308608808a087,
    0x18408418308318608618a08a18508518208209000000019009000000018e08e00000018a08a00000018308308400000019209200000018c08c00006c06005f04f03602601700008908f08d08508208a08608808309208c087,
    0x09208908608508808a087,
    0x18308308400000018508500000018808800000018208200000018508500000018508508418308300000018708708a00000018e08e09300000018b08b18e08e18d08d18a08a00000019209218308318c08c09318208208f00007606806606405805604301f00f00600008d08b08a08508408909108808608308e08209208c087,
    0x18f08f08400000019209200000018708718b08b18608600000018c08c18808808408709200007607207106100009309108509008c08d08a086083087092088082,
    0x19209200000018908908c08600000018808818408418308308618208208709200000018b08b00007207106105c00009309108b08508608a09208c08308d088,
    0x19309318b08b00000019309318b08b00005f03f00008809208308a08d089086082,
    0x18508500000018e08e18b08b18c08c18908918608600000018208219209208500000018808818208208509200000019209208e08608208a00000019309318f08f08400007807706306104303600008e08209308908609208708808c083,
    0x19309318f08f08400003600008f08c09208708608a08d088083,
    0x18408418b08b09300001f00008b08a08d08908208808c092086083,
    0x09309208e08408c08808308d08708a089086,
    0x18408400000018508508400000019309300028308300038318300005600c00018b08b18908918608618508519309300000019109118c08c18908918308308400000018908900000018308300000018e08e18708708608208a00000019309319109118d08d18f08f08400000019209208f00007807606005f05e05d05604302e02600009008708408b08608908d08208808309208c,
    0x19109100000018608600000019209208608200000018908908608508209200000018308300000018c08c18808818708708208608e08a00007c07b06306105202300009308e09208708b08608d08c083088,
    0x18308300000019209218308308b18908908c08600000018308300000019209218308308b18908908c08600005205103203100009208508608308a08d088,
    0x19009000000018608618c08c18908900000018308308400000018808808c08900004001701601500008a08908208b08d08608708c088092083,
    0x18b08b00007c00008c08408508d08608309208a087088,
    0x18408400000018508518408400000018308300000018508518408400000018308308400000018708718e08e08608208a00007e07607205805604300008609108b08408708308c09208908d088,
    0x18708718b08b08500000018b08b18608618508518208209000007306c00009308b09208708408308d08908c08a088086,
    0x18b08b00000019309318508509018208200007c02c00008408309208708d08c08a086088,
    0x18908900000018808818308308400000018e08e18a08a00000019309318408409000000018c08c00000018c08c00006602601f01e01701600008a09108408208f08308b08908808c087,
    0x18608600000018508519009000000018408400000018808800000018808800000018408418b08b09300000018908908d00006303f03e03703600f00d00008f08b08209308609208808908c083,
    0x18508500000018808808c00007c05100009108a08409309208908d08708b08608c088083,
    0x28308300038318300005601c00018508518408418208218f08f18a08a00004f00009208f09108c08b08808d089086083,
    0x18a08a18608608508200000018308318208218908918808809308500002400600009008608309108408a08908c088087,
    0x18608600000018a08a00000018808800003302c01600009309208b08408d08908c08a086088087083,
    0x18608600000019109100007303c00009108b09308d08c086092084087083088,
    0x08a08c08408d089088092083,
    0x19109119009018f08f18e08e18b08b18908900000018b08b18e08e08500000018708700000018208200000018a08a00000018408400000018b08b18708718408408f00007f07307105405303e03600009308608308d09008e08408908a08c088087,
    0x19109118308300007200009208808d08e08708908608a,
    0x18208200000018508500000018e08e18508509300000018c08c08418308309300028608618900038618608900006e06c00018708718608618e08e18808809008f08500005405000f00e00700009108f08908508608209308e08308c088087,
    0x18208200000019309300005405000009308308c086092082089085091088087,
    0x18508500000018e08e00000018708709218808808518208209108e00000018408419109118608600000018f08f18b08b18c08c18808818308308400007006f06105a02e00009108e08208b08908609309208d08c088087083,
    0x18f08f00000018708709200007002200009308e08908c08a085091086083082092088087,
    0x19109100000018908918c08c08600000018308300007a07904a00009208e08608d09308c08b087083088,
    0x18f08f18908918708718608618308318408400000018b08b18608608c00000018208200000009008508200000018708709200007a07906c02402200009308c08b08e08608209108308d09208508a088,
    0x08208d08808c08708908a086,
    0x19009018b08b18f08f18a08a18e08e00000018e08e00000018b08b00000018208200000018f08f08500000018f08f18a08a18808818708718408418308308500000018808800000018408400000018408408f00000018908908518308308f09300000008908d00007807706b04c03f03e03703602e00e00d00009209108409008b08208d08708908308808a08c086,
    0x18208200000018a08a09208708600000019109108500006c03102c00009108b08508308d08608208c08409208e08a088,
    0x18408408f00000018b08b19109108500000019309319109118608618308308518208200000019109118a08a18808818708718308308518408400005e03b02c01e00009108409208b08d08908c08808708a086,
    0x08d08808c08708908608a,
    0x18208200000019309319009018c08c18708718308308518408400000019209200007c05605200008408c08b08308d08908a08709208e088,
    0x18508500019000009000004f02400018308318208218a08a18908918508500000018a08a00000018e08e18a08a18708718308309200000018708700000018c08c00000018c08c00000018808818308308400000018608618508518b08b09008408300000018e08e18808809008500000018808818308300038518528508518200028e08e08718a18500038e18e18708a08500028508538518508200007006e06c06a00018c08c18e08e18208209300007006e06c06a03902f02e01601200f00e00700009008f08e08908408208d08808308c09108b087,
    0x19009018b08b18f08f18e08e18a08a00000018508500000018708709200000019109118808818608618508518a08a18308309200000018508518f08f00000018408400000018808800000018808800000008908d00007f07e07905a03f03e02f02e01500009308408209209109008908d08808c08708608b083,
    0x18708709200000018708708c00000018308300000018808808c08700000018b08b18208218908918308318808818408409300007905504a04900700008f08e08708408608c08d09108b088083,
    0x18e08e18208218b08b09018c08c00000019109109200000018e08e08508200029109108718a18500039119118708a08500003603400018e08e18708718608618808808509300000019109108509300004702a02400700600009008608509108308208b08908c088087,
    0x19009018a08a18908918808818708718308308c00000019109108500000019109109200000018808800000018708709209100004903402a01601200008509108b089082092086093088087083,
    0x18708708c00000018708709208600000018708709209100000018a08a18608618e08e08200028708709218818900038718719208808900003e02d00018a08a18808818408418308309209100006903902201401200009208d08208b08708608e084093083088,
    0x18708700000018c08c00000019309308f18a08a18e08e08200000019209200000018d08d08c00007905f02401e01d00008508209108e08b08608709308908d088083,
    0x09008a18208218608609308b00000009008a18208218608609308b00000b00700008d09208308c089,
    0x19209200000018808800000018608600006606300f00008d08409308f08a08308c092088089086082,
    0x18508500000019009018b08b00003c03000008b08708608908309208c08d088,
    0x18e08e19109100000018608600000019309300000018608600000018808800000019309318f08f18308308400000018c08c08300006c06b05004f03302a00a00008f08b08708408c08a08608d089088,
    0x18f08f18e08e18608618308318208218408400000018508518308308400000018908908300000018f08f08518808800006c06a04a03300009209108f08b08808608408a08908c08d,
    0x19309318e08e18b08b18608618208200000018608600000018308300004003f02a00009208b08608d08908c083088,
    0x18708718608618508518308319109100000018808808a00000018308300007a06305a00008f08908608b08408309208c08808d,
    0x28708700038718700007d00300018608618708718d08d18b08b18a08a00000018d08d00000018308318f08f18c08c18808818608600000018808800000019009018308300000018c08c08a00007f07d07b07906e02b00008b08a08509308f08e08708408609208c089082,
    0x18808800000018d08d18708708e18208209008a00006b00700008b09308309208c086082089,
    0x19009000000019109119309300000019009019109118308300000018808808a00007005002e02b00008b08a08209308f083086092087088084089,
    0x18d08d18408408300006a00008408208c08608509208a088089087,
    0x19209219009018d08d18308300000018c08c00000018208209109308f00007e01b00a00009108a09308508208b08f08408908c087,
    0x18c08c18808818708718408418308300000018808800000018c08c00000019009018308309300000018808818308309318608608d00000018c08c08300003e03b01d00e00d00a00009008d08708f08b08508409308309208c082089,
    0x19009000018500008500005800b00018408418a08a18708718308319009000000019309300000019009018b08b18708718d08d18408409100000018808800006005e05004e01b00008a08708508808209308b08f08d084089,
    0x28208200038218200005102c00018608618508518408418308318208200000018608600000018308300000018b08b18908918808818608618308308d00007c07b07a07900009209008b08208f08c08408508a089088087,
    0x18608600000018208218908908509308f08300006300a00009208b08409308608708a08d08308908c,
    0x19009000000018608618208208519209200007807300008708408a09308608c088083089,
    0x28f08f08c00038f18f18c00007604300019209218608618b08b18a08a09000003800009108f08b08a08909309208308c08608808d084,
    0x18508519309309000001800008c086084087092083089088,
    0x18808818708718b08b00000018808818708718b08b00000018c08c08300000018c08c08300003302b01200a00008a08f08b08408c08208d089,
    0x18608600000018508518a08a18608618208200000018908900000018b08b09018308308400000018908908d00000018608618d08d18808808408300007305805201601501200009108208f08e08b09308408a08908308708c,
    0x28408400038418400004703200018408419109118608618a08a18208200000019109100000019309318f08f18b08b18308318408409000000018408400000018b08b08d08908600007807605805603100009108a08909308b08f08408708308c,
    0x19209200000018708700000018e08e18a08a00000018608600000018908900028208200038218200007c04200018808818608618408418508518f08f00000018b08b18808808f08708400007e07d07b07307103b03100008e08709209109008a08408d08909308c088083,
    0x08f08a08d08308c089,
    0x18208218f08f08e18b08b00000018908908d00000018208218f08f08e18b08b00000018908908d00005304503302500008a08f08b09308908708308c,
    0x18708718b08b08500005b00008c08308f08a08808408d089,
    0x18208218f08f08e00007300008d08908b09208609308308c,
    0x18708708e18c08c18908908408b08d00000018808800004501b00009308f09208808408a08308d08c089,
    0x19109100000018f08f08e18b08b18608600000019309300003803302800009309208408b08608908d08308c,
    0x09109008c08a09308408f08b08d089088083,
    0x18208218508500007a00008609108308f08908408c08b08d,
    0x18608600000018308318208209218708709108500003b01200008f08d08408a08908808708c,
    0x18a08a00000018508508200000018808809208908600003803401900009309108508208b08a08908d08408608708808c,
    0x19109100000018f08f18208208e18a08a00004003b00009308209208408808908d08608c,
    0x08c08409208d083089088,
    0x19109118508508200000018f08f18508518a08a08200000018b08b09000000018f08f18508508200005a05403002c00008b08509108608408309208d08c089088,
    0x19109100000018b08b00000019309300038218218f08818c08300028208208f18808c18300000d00a00018d08d18208209118c08c08308400007006f05000600009108f09308308b08408608c08908708d088,
    0x19009000000019209200000018d08d18b08b18208218a08a18808818608608e00007407203700009008f08d08408309308c08708208808a089086,
    0x18f08f18308300000019109100007a03e00008408309208608908808708c08a,
    0x29309318800039319308800006c01300018808818708718308318208208f00007a00009308b08408209208308808c08d08708908a086,
    0x18e08e00000019209200000019109100000018b08b08e00000018908900000018808800000018b08b18508518308309108400000019009009308300007f07e06806705602a02600600009209108e09008908408208608f08708b09308c08308d088,
    0x19209200000018308300003e02600008d08609309008c08b087083088,
    0x18508518f08f00000018308319309318a08a00000018c08c08300000018508509108f09308300000018908908d00000018d08d09118408418c08c08300003f01f01600e00d00600009208508308209308a08608d09008708b08c089084,
    0x18f08f00000019009000008f08218d18908618808700018f18208d08918608818700006102300018708718d08d18608608e09008200000019209218708708508e00000018408408509208808700007805804303303100008a08808308409308b08c087086089,
    0x18c08c18708718408419109118508518208208f00000018308300000019009000000018208200000018908908d00000018708700000018808800006c06005804803d02d01600008609308c09108508a09208208908e088087,
    0x18308300000018908908d00000018408418808818608608300000018a08a08808600007e01d01601500008608508208409208e08c08a088089087,
    0x19109118b08b18808818608618208218508500000018508500006005c00008208e08d08508408608a08909208c087,
    0x28908900038918900006b02e00018c08c18608618508518308318208200004800009308809208408b08708d08a08908c086,
    0x18d08d00000018a08a00028208238518500038218228508500004902600018508518a08a19209218308319109118c08c00000018508500028208219000038218209000004b02400018a08a18908918708718208218508509200000018308300000018808800000018808808300000018f08f18b08b09008308400000018508518408408308f09309100007d07006e06c06a05e03d01601200600009108d08c08408e09309008f08808208508908b087,
    0x18e08e00000019209218808818c08c18308300000018308300000018808818308309100000018c08c18308300000018908908608d00000019009009308300007b05e02e02601601500600008d08809208c08309308e08508208409008708b089,
    0x18708708c00000018308300000018508518308318208209100000018d08d00000018808808c00000018808808300005504e04603d01d00600008d08508309008e08f08209308708808b089084,
    0x19309318b08b18608618508518308318208200000018308300000019309308f00000019109100007005004802e00009209008b08f08e08c082085093089088087,
    0x19109118e08e18b08b00000019109118e08e18b08b00000018208200000018608600000018208200000018608600000019009009318d08d09118408408300000019009009318d08d09118408408300006b06704c04b04804700a00600008709208b08d08908a08608408c,
    0x28908918d00028908908d00001500600018d08d18208219109118808818408409008300028908918d00028908908d00000d00600018d08d18208219109118808818408409008300001200a00008f08c09308608b08d089084,
    0x18b08b00000018908900000018d08d18908918608618208200000018908918d08d08300000008908d00000018d08d18908918808808308400007707505801601501200009309209108308b08d08408e08908a08708c,
    0x18f08f18d08d18608618a08a18708700000018a08a18608618f08f00000018908900000018d08d18908918608618208200000018b08b08518308309100000018608618308318208209308b00000019009009308300007f07707505802600700600009108609208708209008e08408909308d08308c088,
    0x08708609308d08308908c,
    0x18b08b00000018908909118d08d18708700000019309300000018608618d08d18b08b00000018908909118d08d18308300000008908d00000018b08b00000018908909118d08d18708700000019309300000018608618d08d18b08b00000018908909118d08d18308300000008908d00005705504804704604503703502802702602500008608b08d08908708308408c,
    0x08608f08309308d089088084,
    0x18f08f18e08e00000018208200007706800009108f08308909308b08d08608408c,
    0x18408408f00000019109108f18d08d08300000018908908d00005604604500008f08b09208d08309308408c08908a088086,
    0x18b08b00000019309300003702800009108e08b08708409308608908308d08c,
    0x19009000007c00008f08708309308c08408808a086089,
    0x19209218908918608618b08b00000018908900000018a08a08200003f03d02400009309208608d08408a08908808708c,
    0x19009018408418308300000018408400000018808800007e07a01d00008708909208408c08808608a,
    0x28208200038218200004901800018308318708718b08b18508518208200000018b08b00000019009018208218408418308308f00000018d08d00000018408408c09208600006005f05004f01900008b08608208d08309308408e089088,
    0x18508519109100003f00008f08b08909308d08608808408c,
    0x08f08d08b08208308809308408c08908a086,
    0x19109118f08f18708718508518308300000018508518708708200000018a08a00000018808800000019209200000018b08b00000019209218c08c18608618408418b08b09000007e05a05405204a03002c00009308f08908b08e08708408309208d08c088] = some [] := by
  decide +kernel

-- p = 37, a1 = 4, a2 in [10, 18], 16 certified tuples
theorem c8 : mainCheck2 37 4 10 9
    [0x18d08d18908918808818708700000018d08d18908918808818708700038518500028508500006d03600019009018e08e18a08a18808818308318c08c19109118908909200038518500028508500006d03a00019009018e08e18a08a18808818308318c08c19109118908909200000018808818308300000018808818308300000019309309008300000019309309008300007907505a05602a02600a00600009008808708f08308209108c08409308b08d089,
    0x18e08e18508518408409200000018508500008600018600006701400018908918308318a08a18708718508500028708700038718700005a03300018608618e08e18508519109118b08b18208200000019109100000018a08a00028208218d38518500038218208d28508500006503200018608618308309218508518a08a18c08c00000018708700000018808818308308400000018d08d18908918808818308308400000008908d00000019309309008300007d07807606c06a05805603d02a01a01900a00009008b08408f08d08e08808708208309308c,
    0x18a08a00000018f08f18e08e18a08a18508519109118708700000019109100000018d08d08900000018808809018308300000018d08d09200000018508500028208208600038218218600002701400018708718208218a08a18508518308309200000018c08c00000018b08b09018808808408300007807606a05904a03d03803601d00a00009008f08808e09308708409108d08308c08b,
    0x18508500000018508509200000018d08d18908900000018508500000018508509200000018d08d18908900038518500028508500006805300019109118f08f18808818308318408409200029309308f18400029309318f08400002201200018b08b18308309218908918808808700038518500028508500006804b00019109118f08f18808818308318408409200029309308f18400029309318f08400002200a00018b08b18308309218908918808808700007807607107006e06903603102e02900008c08708408e08d089082090093088083,
    0x18508500000018c08c18808818208218908918a08a18508509200000018908900000018508500000018c08c18808818208218908918a08a18508509200000018908900007006e06906005e05900008f08e08708408808609009308d08c083,
    0x08908d00000008908d00004902900008e08f09008708408c093088083,
    0x19109118708718608600000019009008500000018708709219109108500000018e08e09218708700007905805603d00009008708f08e08c08408d089093088083,
    0x18708700000018908900000018b08b18908918208218a08a18508518308309200007d07902e00009108f08e08b08709008808608409308d08c083,
    0x19209200000018f08f00000018408400000018908908d00000018708709200000018908900000018808800000018308319309308509208409100007e06005e04903d02a01601200009208f08b09109008d08c087082084083093089088,
    0x18508500000019209218a08a18508518908918308300000018d08d00000019109100000018308308518b08b08f08409100007e06e03903401200008808708608208f09008408e09308308d08c08b,
    0x18908900000018308300000018d08d00007902601d00009108b09008e08c08f08408908d093088083,
    0x18508500000019109109200000018a08a00000019109109218908900000018808800000019309308509100003803602c02a01601200009108509008f08308208909308c088087,
    0x18708700000018a08a00000019109100000018508508200000019309300000018308318408409200028c08c18d08b08600038c18c08d18b18600005f04b00018e08e18708718308318808808908d08600006903c03a03402401601500008b08909108d08208608508309308c088087,
    0x28b08b18800038b18b08800007300f00019109118c08c18908918708718e08e00000018708700000018708700000018508500000019109118508500000018808800000018a08a18908918508509200000008a08908600028208218a18728508518318409200028208208a08728508508308419200001a01100018b08b18908909118308309208400007d06d03d03c02c02a01601500a00008908708209208d08b090086084088093083,
    0x18a08a18708709208600000018608618408409009119309308500001d01200008d08b082090087089084093083088,
    0x18708700000019109100000018f08f18308318a08a18608618508519309318808808200000018f08f19009000000018b08b09000000019309318908918d08d18308318408408f00007d05a05403002c02800008c08608508209208b09108908e08309308d088] = some [] := by
  decide +kernel

-- p = 37, a1 = 5, a2 in [5, 5], 11 certified tuples
theorem c9 : mainCheck2 37 5 5 1
    [0x08909209108a087082,
    0x18c08c09318908908418b08b00000018c08c09318908908418b08b00001d01b00008c08b08a08808e086092082,
    0x19009018408400000019009018408400005e05c00008d09108b08608e08808308a087092082,
    0x08908e08609208a087082,
    0x18408400000018408400000018708718508518208219109118d08d18408409000000018708718508518208219109118d08d18408409000000018708700000018708700007e07c06e06c04d04b00008f08d08908808508708308609208a082,
    0x18908918c08c00000018908918c08c00003d03b00008d08809208e08708a086082,
    0x18408400000019209218708718608618c08c00000018408400000019209218708718608618c08c00000018e08e00000018e08e00007e07d07c07b01d01b00008c09209108d08708308608e08a088082,
    0x18a08a00000018a08a00004d04b00008d08908808e08a092083086,
    0x19109118408400000018e08e00000019109118408400000018e08e00000018a08a00000018a08a00000018808808c08900000018808818608608c08900000018808818608608c08900005e05d05c05b04d04b01701501300008908d08808209208708a086083,
    0x18e08e18a08a00000018a08a00000018e08e18a08a00000018a08a00000019209218508518808818308300000019209218508518808818308300000018808818d08d18a08a00000018808818d08d18a08a00000018808818e08e18d08d00000018808818e08e18d08d00000018908919209218308308808c00000018908919209218308308808c00005e05d05c05b05605404d04b01d01b01501300008f08d08708808c089091083082086,
    0x18e08e00000018e08e00000018b08b08d18908908f18308308c00000018b08b08d18908908f18308308c00000018f08f19309319109100000018a08a00000018f08f19309319109100000018a08a00006d06b04504302e02d02c02b00008c08d08908808208a087083086] = some [] := by
  decide +kernel

-- p = 37, a1 = 5, a2 in [6, 6], 140 certified tuples
theorem c10 : mainCheck2 37 5 6 1
    [0x18708708a00000018708708a00000018b08b09318c08c08418908900000018b08b09318c08c08418908900002902501b01700009008c087089086092082,
    0x18708718808808d08a00000018708718808808d08a00002902500008e08c089088086092082,
    0x29309308d00039319318d00005e03500018e08e18d08d18a08a18908918408418708718308318208209100029309308d00039319318d00005e03900018e08e18d08d18a08a18908918408418708718308318208209100000019209218208218b08b00000019209218208218b08b00000018e08e18a08a00000018e08e18a08a00000018808808d08a00000018808808d08a00006a06605a05603903502902500008e08d08b08f08c08a083087086089088092082,
    0x18608600000018608600000018708708d18a08a00000018708708d18a08a00000018c08c00000018708718a08a18608600000018c08c00000018708718a08a18608600000018708708d18a08a00000008708a00000018708708d18a08a00000008708a00007907506906505b05905705504b04904704500008e08908a087092086088082,
    0x08708a00000008708a00004904500008d08908f083088085086092082,
    0x18c08c18908908400000018708718b08b00000018c08c18908908400000018708718b08b00000018808818508508418f08f00000018a08a08700000018808818508508418f08f00000018a08a08700000018608600000018608600000018908918608608708d08a00000018908918608608708d08a00007b07907707506b06906706503903502902500008e08d08708a092088086082,
    0x19209218708718608619109100000018608600000019209218708718608619109100000018608600000018a08a08700000018a08a08700000018e08e18a08a00000018e08e18a08a00000018608618908908d08708a00000018608618908908d08708a00007a07907607506906503903502902500008e09208c08a08d086083082088,
    0x18c08c18808818608618208208e08708a00000018c08c18808818608618208208e08708a00004904500008d089088092083086,
    0x18808818d08d08e08708a00000018808818d08d08e08708a00000018b08b18c08c18908909308400000018b08b18c08c18908909308400000018608608c08900004904501b01701300008d08908708209208c088086083,
    0x18b08b09118408418d08d18808808e08a00000018b08b09118408418d08d18808808e08a00004904500008d08f08908808308c082086,
    0x18d08d18808818608608e08708a00000018d08d18808818608608e08708a00002902500008d08c085089088083086,
    0x08c09009208a087082,
    0x18d08d00000018a08a00000018d08d00000018a08a00003703502f02d00008b08e08608d08a088092082,
    0x19309300000018908918708718208219009019309318308309100000019309300000018908918708718208219009019309318308309100000018208200000018208200007807607006e05204a00008c08b08608308e08d08808a087092082,
    0x18708718608618208208b09108e00000018708718608618208208b09108e00001500d00008609208f08a087082,
    0x18408419009000000018408419009000005805000008309008f08808708508608d09208a082,
    0x18908909318308318608618708708e08b00000018908909318308318608618708708e08b00001500d00008608d08708a092088082,
    0x19209218708718e08e18308318208209100000018208200000019209218708718e08e18308318208209100000018208200029309300029309300001c01000018c08c18708718208209108b08e00029309300029309300001c01800018c08c18708718208209108b08e00005605204e04a01500d00008c08608309208208a08d088,
    0x18408400000018408400000018d08d00000018d08d00007807001700f00008908309008608809208d08a082,
    0x19009018408400000018508500000019209200000019009018408400000018508500000019209200000018608608c08900000018608618808808c08900000018608618808808c08900003803403203002c02a01b01300b00008c08608308709208208a08d088,
    0x09108318b08b18e08e08c08600000009108318b08b18e08e08c08600002901900008a090092087082,
    0x08a18800018a08800003601c00018508518908918608609318c08c00000019009018c08c18308318608618708718b08b00008a18800018a08800003602c00018508518908918608609318c08c00000019009018c08c18308318608618708718b08b00002f02d01f01d00008c08a08808608e08b089092082,
    0x19109100000019309309100000019109100000019309309100000018908900000018b08b18a08a18e08e08c18908908608300000018908900000018b08b18a08a18e08e08c18908908608300007006e06005e02b02901b01900008d08608808a08e08408b089087092082,
    0x18b08b18908900002f00008a08708c09008e086092082,
    0x08c08a08e088086092082,
    0x18b08b18508518308300000019009018408400000018d08d09300000018b08b18308309118d08d00006a04e03f03d00008d08b08c08408708608e08a088092082,
    0x18e08e18708718a08a18608600000019209218608608308800000018708700000018608618908908818508508309200000018708708a00000018e08e00007d07106506103102f00008d08b09308c08909208808609108708f082,
    0x19209218508508800000018e08e00000018a08a08708808509200000018d08d18708708808c08308a00000018908900007106f06103100f00009008c08809308b09208d089086082,
    0x19109118e08e18a08a18708700000018708718a08a00000018208208509200000018408400000018a08a00000018808808c18608608300000018d08d08808a00007607106105003d03903100009208e09108f09308a08808708408608d08b089082,
    0x18c08c18f08f18508508908800000018c08c18f08f18508508908800004302300009209108a087082,
    0x18b08b18708708418208208608909200000018e08e00006100f00008c08809108e08609008a092087082,
    0x18d08d00000018608600000018c08c09308418b08b18908900003f03d00f00008609209008808c08e08a087082,
    0x19209218208218508500000019209218308308600000018208209200000018208200000018808818c08c18e08e08608a00000018508500007407106105205104c00008f08908c08408308a08808609008208b087,
    0x19109100000018b08b00000018408419009000028308300038318300005c01600018908918608618508519309318c08c00000018508500000018208200000018908918708708c08b08600007e06e05004f04c04a04900008b08409109008d08308609208708808e08a082,
    0x19009000000018f08f00000018408419009000000018e08e00028408400038418400006802d00018708718508518208218408418908900000018708700000018c08c18208208f08908800007805805004f04c04704300009309108f08d09008c08308808a087086085092082,
    0x18f08f18c08c08400004c00009208208909108508808a087,
    0x18808800000018508500000018408418308300000018808818c08c18a08a08600000018708708a00000018508500000018e08e00007406405c05905104c00f00008c08b08908e086090085092087082,
    0x18708718b08b00000018908918b08b08418208208709200000018c08c00000018608600006906103f03d00008d08c08b08808608a08e087092090082,
    0x18c08c00000019109100000018608600000018208209200000018208200000018b08b09100000018e08e00000018a08a18e08e09108608300007f07e07d06105204e01d01900009108c08909208d08308708f08b08608a08e088082,
    0x19309318c08c18908918708708418b08b00000019309318c08c18908918708708418b08b00004f02f00008808d08a09309008c092089086082,
    0x18808818d08d18a08a00000018508500000018208208509200000018208200000018908908608d08a00000018c08c09300000018608618a08a00000018408418f08f18808808d00007106c06105205101f01d01700009308408908a08308e08c088086090087082,
    0x18308318208218a08a18e08e18708709100000018408400000018508500000019209200000018908900000018d08d09300000018a08a00007607006c06a02b01f01d00008c08b08308e08709208808608d08a089082,
    0x18f08f00000018e08e18708709100000018408400038518508c00028508518c00006800d00018308318908918808818508518408400000019009000000018a08a00000018c08c09308418b08b18908900007807607006c05805700f00008d08b08509308908a08808c083086092082,
    0x38d18d00028d08d00006800d00018708718508518208218308308400006c00009308d08308e08a08c087088085089086092082,
    0x18408400000018308300000018808818508518308300000018508508400000019309300000018d08d18c08c18908918808818308319309300000018608600000018d08d08818708708308608a00000019309318c08c19009018908918508508400000018908900007c07a07206c06005f05d05105004f00008c08a08808308608708508e08d08b089092082,
    0x19209218208208600000019209218208209100000018b08b00000008209200000019309300018500008500004801b00018208219009019309318b08b18308309100000019009000028f08f09228c08c00038f18f19238c18c00004e01900018a08a18208219309309119009018708700038218200028208200007c04100019309318408418208218f08f18908918308300000018308300000018e08e09118308308600000018808808d08a00007106e06d06106005e05805603c03a03903100008d08908608408c09208e08308f08b08a088087,
    0x19109100000019309309100038518500028508500005800c00018c08c18a08a18708718308318608609100000019209218208200028808808c18600028808818c08600005101900018a08a18908909118208218e08e08b00000019109100000019309309100038518500028508500003800c00018c08c18a08a18708718308318608609100000019209218208200028808808c18600028808818c08600003101900018a08a18908909118208218e08e08b00006005e05d04a04904003e03d02a02900008b08608208f08309208708d08e08a088,
    0x19009000000018e08e18a08a18708718208209100000019109100000018a08a00000018f08f00000018408400000018608608c00000018908918808808c08608300000018508518f08f18808808408900007807606005d05803001b01900b00009308e08c08408f08b08908508d08608708808a083082092,
    0x18b08b00000018208200000018908918408418208218e08e18a08a18708709100006e06a03600008e08c08b08408d08908508608309208808a087,
    0x19109100000018208200000018408400000018308300000018c08c18808808608300000018d08d08808a00000018908908400000018e08e00007e07207005c05905104c01d00008408309108f08608d08808508a08908b08708209208e,
    0x18b08b00000019309318908900007d05f00008d08908709208608e08a088082,
    0x18c08c18608618a08a18408418208209000000018f08f00000018708700006605805700009308f08d08c08908308e08808508609208a082,
    0x18f08f18608618c08c18b08b18908918708700000018708700000018608600007f07702d00008e08d08709208808a086082,
    0x19209218708718608618408400000018608600000018208208500006e06d05200009208708308d08c08608e08a082088,
    0x18f08f00007800009308e08908808d08309208a082086,
    0x18408409300000009318b08b18c08c08900000018608608c00001f01b00b00009308708408908d08309208c08e08a082088086,
    0x18a08a18708718608600000018608618308309200000018c08c00000018708700000008708a00000018a08a18708718508509208308800007d07105f05705103100009209008d08c08608a08809308709108f082,
    0x18a08a18708708800000018408400000019109100018e00008e00004d02c00018708719109118f08f18d08d18408400038b18b08a28408400028b08b18a38418400004702400018708718308309018408419109118208200000019309318408409000000018508500000008708a00028708700038718700007704900018808819009018408418d08d18c08c18b08b00000018d08d00000018d08d09018508508800000018608608309200007107006e06806605805405103f03703303100008c08a08808908309308508f08b092086082,
    0x18e08e18808818d08d18908918c08c18708700000018b08b18608618308319209218c08c00000018708700000018a08a08709200000018a08a08709208508800000018e08e18608608708a00000018908900007f07907707105103102f00008e08b09008709308808a08908d086082,
    0x18a08a08709200000018408400000018408419309318b08b18908918608600000018508509000000018208209209008500000018a08a08718808809208500000018608618308309208708a00029309318908518400039319308918508400003c03800018c08c18908908418208209108b08e00007107006f05605205103100d00009108708409308c08b08308f08e08a08d086088082,
    0x19009000000018508500000018a08a08808700000018c08c08e08808708a00000018d08d00000018608618308318208208708808509200007807407105104703100008508408308f08808a08908d082086,
    0x18a08a08700029109118608b00029109108618b00006e03e00019209218608608808e08708a00000018408400000018808818208208509200000019309318e08e18c08c00000018808818908908c00000018d08d18f08f08408900007105105003101f01b00b00008708308f08c08408208a08808908d086,
    0x09208e08c08f08a087082,
    0x19009000000018408409000000019009000000018408409000000018c08c00000018f08f19209208918c08c18508508808d00000018c08c00000018f08f19209208918c08c18508508808d00007006806005802b02301b01300008808308609309208508f08c08708a082,
    0x18b08b00000018308309218a08a08d18808808600000019309318d08d18c08c00000018e08e00000018b08b00000018308309218a08a08d18808808600000019309318d08d18c08c00000018e08e00005d05104f04d03d03102f02d00008c09008608a08709108e088082,
    0x18608600000018c08c00003d02f00009308d09208608808e08c08f08708a082,
    0x18408408d08908609200000018408418908900000019209218608600000018708708a00000018208209200000018a08a08d18808809218208208600007106c06a06105205100009209008b08408609108e08a08308f08c088087082,
    0x18408400000018608600000018f08f18d08d18908918c08c00000018c08c00000018b08b00000018208209200007e07d07006f05e05200008b08d08309208f08c08708608e08a088082,
    0x18a08a18708718608600000018d08d18a08a18608618c08c18908900000019109118e08e18c08c18708718908900000018708700000018808808918608608408d00000018308308609200000018f08f18708718b08b08c08600007d07006f06703303102900008d08909008f08b09308308a087086092088085082,
    0x08e08808908508609208a087082,
    0x18f08f18c08c18608618908918808818508508400000018608608900000019209218308308908600000018908908400000008708a00000019309318c08c18b08b18908918308300000018508500000019309300000018508500000018b08b00000018c08c00007407307106c06106005405004c03d02f00009209008d08808b08308a08c08708f08509108e082,
    0x18408400000019109119009018408419209218708700000018a08a00000018d08d00000018f08f08408808918608608d00007807604701f01300009308f08b08508e08308908808d08c09208608a082,
    0x19009018508519209218a08a18208200000019209218208218608608900000018708708e08a00000019309300000018508500000019209218508508d00000018308308609200007607106105003403303100008a08509008b09308409208608208808308f08c087,
    0x19109100000019209218508518208209000000019309300000018408400000018b08b00000018508500000018808808900000018c08c18608608d08908800000018e08e18b08b09308418608608c00007e07605004003e03401b01300b00009308908508408b08708f08c08308808e08609208d08208a,
    0x18408400000018408409000028408400038418400005d01000018608618308318508518208218808809000000018a08a18708700028608608918800028608618908800005101300019209218c08c09018708718508508f00000018408400000018408409000028408400038418400003d01000018608618308318508518208218808809000000018a08a18708700028608608918800028608618908800003101300019209218c08c09018708718508508f00006005805404704304003803402702300008f08808708b08d08a082083086092085,
    0x18f08f18e08e18d08d00000018308308400000018f08f18d08d18c08c18508509018308300000019309309018f08f00006705c05402800008f08909308308808208a087086092085,
    0x18408400000018808800000018a08a18208218f08f19009018908900000018408418908900000008708a00000018508500000018508500000018708718508518308318408419109118d08d09000000018f08f09000007807407006c06105404c03602800008e09008b08808d08608508f08308a08708209208c,
    0x18e08e18b08b00000018b08b00000018708718b08b18608600000018f08f18708718508518808800000018a08a18508518808808709200000018e08e18b08b00000018b08b00000018708718b08b18608600000018f08f18708718508518808800000018a08a18508518808808709200000018a08a18608600000018a08a18608600006f06d06906706105f05d05905705102d01d00008d08908b08708a086093090088082,
    0x19109100000018b08b00000018a08a09218208208708600000019109100000018b08b00000018a08a09218208208708600000018e08e00000018e08e00006e06d06105e05d05102d01d00008c09108608d08a08308b08e082088,
    0x18c08c18908900000018d08d00000018c08c18908900000018d08d00005f05703f03700009208808709308908d08a086082,
    0x18408400000019209200000018608600000018608618908918508509200000018a08a18708718808809208500000018408419109100000018608600000008608908d08a00007c07a07907106105e05d05100008d08c08908b08a093092090087086083088082,
    0x18f08f18e08e18908918c08c18b08b18708700000018708700007f07700009208709308c08f08308d08608a088082,
    0x18f08f18608618c08c18908918708700000018708700000018608600000018908918608618208218808808718508509200000018c08c00007f07703903101f00009308b08e08709008809208d08a083086082,
    0x38818800028808800006f03300019009018c08c18708718608608418b08b00005d00008d08509309208808708308a086082,
    0x08400029109108c00008400018400039119118c00006605302c01d00018a08a18508519209218608618308308400000018608600000018a08a08700000019309319009018f08f18508500000018508500000018d08d18c08c18a08a18608618908900000018908900000018d08d08908708608a00000019309300028508528308300038518538318300005c01600018b08b18508518308319309318908900000018e08e18b08b08400000018d08d00007c07a07907107006c06005f05105004f03f03700008a08808708e08b09208d08c090083082,
    0x19109100000018608600000018208209200000018a08a18708709208200000018b08b00000018908918508518208218608618308300000018708708608908d08a00007e07d07106104e03a03100009209108d08608a08709308c08b083088,
    0x18b08b09100000018e08e00000018308300000008b18e08e09118308308600000018b08b09100000018e08e00000018308300000008b18e08e09118308308600004e04d04a04902e02d02a02900009208e08c08608308a08d088,
    0x18408400000018c08c00000018808818508518308318208208609200000018608608c08900000018f08f18308308908c08600000018608608908f08c08408d00000018c08c18b08b18808818908918308308409300008309308818a18900008618c00018608c00018319318808a08900001b01901301100018b08b09318308318808808900004003f03101b01901300f00b00009309008709208b08e08c08a08208d086088083,
    0x18408400000018b08b00000018508509018208209100000018308309209008508200008e18418918a08819208500018e08408908a18809218500000a00600018908918708708418208209108b08e00007e07d02602200d00009208708c08308d09308608a085088,
    0x19309318b08b18c08c18908918708718608600000018a08a08708600000018f08f18908918c08c19009018508500000019109100000018908908400000018808808900000018d08d08908608708a00000019309300000018308300000018308309209008508200007f07107006e05c05305105004c02200009008608509108709208f08a08c08d08308b08e088,
    0x18708718808800000018708718808800006705700008808d08a089092083086,
    0x18708708e18a08a00000018d08d08918608608208a00000018408400000018808818208208509200000018c08c09300000018908918808818308309308418c08c09008d00007106106003100f00700008b08a08f08908209308809208c086083,
    0x18408400000018808818908908400000018d08d09300000018608608c08900006001b00f00b00009208c08708f08808208908d08a086083,
    0x18d08d00000018d08d18408418308308f18c08c08908800000018d08d00000018d08d18408418308308f18c08c08908800004704302702300008a08908808d092083086,
    0x19009018f08f00003800009308d08908808a082092083086,
    0x18408400000019309318c08c18208219109119009018908900000018908900000018a08a00000018708718a08a08908800000018e08e18608608808708208a00000018508508400000019309300000018c08c18b08b18508518308319309318908900000018f08f00007c07006f06706306105c05004f03800008e08708c08908808a08208b08309208d086,
    0x19209208200000018708718608608208e08a00028208218a08818f00038218208a18808f00006805800018a08a18308308608508209200000018408400000019309318408400000018608618c08c08900000018b08b18308318808808909308408c00007105103103001c01b00b00008208d08b08909308709208608c088083,
    0x18408400000018b08b18c08c00000019309318408400000018608608c00000018308300000018f08f18808809118908918308308c08600000018408400000018b08b18c08c00000019309318408400000018608608c00000018308300000018f08f18808809118908918308308c08600000018808808900003002f02c02b02a02902001f01c01b01a01900b00009208708208608908a08d088083,
    0x18408400000018408419309318908900000019309318408400000018808808900000018d08d00000018d08d18b08b18608618c08c08908800000018408400000018408419309318908900000019309318408400000018808808900000018d08d00000018d08d18b08b18608618c08c08908800000018608608c00005004f04c04b04704303002f02c02b02702300b00008a08208d08708809208c086083,
    0x18308308400000018f08f18908908408c00000018808808900004c04b00b00009308408208c09208308d08a087089085088086,
    0x18408400000018908900000018e08e18608608808708a00000018408400000018308308400000018808808900000019209200000018d08d08409300000009318b08b08918608608c00007006c06106004c04b01400f00b00008908608e08708408f08208c08b08808309208d,
    0x18d08d00009300019300007f00300018b08b18a08a18808818708718d08d00000018808800000019109118d08d18c08c18808818608608300000018e08e00007f07d07b07902700009309008f08e08b08908808c092086082,
    0x18b08b08700000019209200000018e08e08700000018a08a00000018d08d18a08a18808808300000018e08e08a00007106606503d03902900009309208a08d08408f08c08808b08e089086082,
    0x09008d08708308808608c08909208a08e082,
    0x18208200000019209200000018a08a00007202601d00008908308d08708408c09208208a08e088086,
    0x19109118d08d18a08a18308300000018f08f08308808c00000018708700007e01901700009008309308808f08908c08608b087082,
    0x19309318f08f18908918d08d18408400000019109100000018408400039119108300029109118300004f02c00019109118b08b18708718208209018408400000019109118808818708718508518408409000000018708700000018508500000018f08f18808818908918708700000018d08d00028608608c00038618618c00007f04900019209218b08b18a08a18408409018d08d00007006e06806605805705404703f03700008f08d08509309108808908309208c08b086082,
    0x19209200000018708700000019009000028f08f28c08c38b18b38318318500038f18f38c18c28b08b28308308500005600900018408419009019109118a08a18708718308300000019309300028f08f08d00038f18f18d00004800b00019009018f08f19309318b08b18208209100000018a08a00000018e08e08a00000018908908d09118208208600000018d08d08a18608608c08808300007607506005e05004e03e03902901900009208708608308408d08808c09308f08e08208b089,
    0x18c08c18308318a08a18808800000018808800000018e08e08a00000018f08f00000019309318a08a09100000018908900028808808c18900028808818c08900001b00300018908918708708808c18608608300006005c05905004e04701900009208509108a08208309308f08b08808408d089086,
    0x28208200038218200005102c00018608618508518208218408418308300000019009018408418908918808818608608d00000018308300000018608600000018908909208508200007c07b07a07902200009008308208908808c08608b08a087,
    0x18e08e00000018308300000019209218508518208218308308400000018f08f18508518d08d18808818408400000018f08f19109109000000018708700000018508500006705c05404002802702400008d08c08908a091083082088087086092085,
    0x19209208200000019009000000019009018c08c18408418208218b08b18308300000018308300000018e08e08d18a08a00000019209209100000018708700000019309300028f08f18500038f18f08500002800b00019009019309319209218a08a18708709100000018c08c08d18808818708708608a00007107006e05a05903603503002e01900008e08d08c08b08908408309208a086088087,
    0x18f08f00000018d08d00028308308409208618c00038318318419218608c00004300b00018708718908908f08c18608608300000019309300007006f04903000008f08408d08c09308308a092085088089086,
    0x18c08c18808818b08b18a08a18608608700000019209200000018e08e08a00007907603100008b09309108408d08c08a08e088086082,
    0x18f08f00000018908900000018808818e08e18c08c00000018e08e09018308318908918608608808c00005004f01701300009308f08708308d08908a08808c082086,
    0x19209200000018808818508518208209118e08e08b08700003600d00009308d08c08208608a08e088,
    0x18e08e09018808818608608d08408c00000018a08a00004302600009308308d08a08708208908c088086,
    0x19309318408400000018f08f00000019309318408400000018f08f00005805405004c00008c08808309108408908f08d082086,
    0x19209200000018e08e18208218d08d18708718a08a18508500000018a08a00000018a08a00000018508500000018e08e18a08a18608618508518308318208209200000018708700000018808818608608a08708c00007e07006f06e06c06a02f02900009008c08a08708308809108f09308608e08b082,
    0x18e00008e00004503400018208219109118d08d18908918408400000019109100000018408400028408400038418400004701400019109118b08b18708718308309018408400000019309318408409000000018f08f00000019009000000018d08d00000018808818408409018d08d00000018c08c00007807605805605004c04003f01f00f00009008809308208308f08708c08b086,
    0x18608618508518208219109118708700000019309318f08f18908918d08d18408400000019109100000018408400038b18b28408408300028b08b38418418300006703400018a08a18908918308319109118408400000018a08a18708718508509000000018f08f00000009000028708700038718700019000009000007f04102c01600018808818208218d08d18c08c18b08b09000000019209200000018d08d00000018908908800000018f08f08408d08808900007e07807605805605004c04003f03e01f01b01300008908808309308a08e08f08c08208b086,
    0x19209200000018c08c18708700000019109118508518308309000000018a08a00000018808808c09218608618308308a08700007e05704e03e01900008e08d08a08608408708209108f08c09308b088083,
    0x19009018708700000018908900000019009000000018c08c00000018d08d00000018808818908908c00000018908918808808718308309208c08a00000008d08408f08900007705704003f01f01b01901300009308f08408e08909108c08208808d08b086083,
    0x18f08f18508518408400000018808800000018908900006005c04700008a08d08f08808908308c082086,
    0x18508509000000018c08c00000018808818e08e18d08d18c08c00000019309309018308308808c00003002f00f00b00009309209108708208f08908d08b08808c086083,
    0x18e08e18a08a08700000018e08e18a08a08700028908918f18408d00028908908f08418d00002300b00018908918808808718308309208c00028908918f18408d00028908908f08418d00001300b00018908918808808718308309208c00006905902901900008c08a08f08408808d089086083,
    0x19309318408409000000018808818e08e00000019209218308309018508500000018908908800000018d08d00000018d08d18408418308308808f08900000019309318408409000000018808818e08e00000019209218308309018508500000018908908800000018d08d00000018d08d18408418308308808f08900005004f04c04b04704303002f02c02b02702300008f08a08d08808908c083086,
    0x18d08d00000019309300006702800009108f08d08c08309308a088085089086,
    0x18a08a18708718308318508518408400000018808800000018f08f00000018d08d00000018d08d18408418308319209208808c00007006c02800f00b00009108e08a08808208308c08f08b08908d086,
    0x19209200000018e08e18b08b08d18c08c00000018508500000018608609200000019109100007a04703403202e00009008f09308b08208308c08a091085086088087,
    0x18d08d18408418e08e18208218c08c18708718f08f00000018d08d18408400000018c08c18a08a18808818908918608618408408d00000018308308400000019109100000019309300006705c05b04c03e02800009209008f08208508309308a08b08808c087086,
    0x18e08e18c08c18b08b18408418208200000018e08e00000019209218508518308318208218408400000018308300000018308308400000018908918808808408d00000019109100000019309300000009018408400000019209200000008808900007e06705c05a04c04b03e02802001e00b00008f08c08308208e08b08909308808509208708a086,
    0x18608600000019109100000018508509018208209100000018a08a19209209100038d18d18400028d08d08400004002f00018808818d08d18a08a18308309208200007903e02601601200009208d08708408a08609108208b093083088,
    0x18608608c00000018908908f08408d08c00000018908908f18308318608608c00000019009018408400000018c08c18d08d18708700000018808808900005904b04902001f00b00009008e08c08d08708908508b08a082093086088083,
    0x18e08e00000019109118408400006f03000008f08208808c08d08a089083086,
    0x18908909008f08d08408c00000018a08a09100000019309300004302e01800009309108b08208908d08c084092087088086083,
    0x28808818900028808808900005300300018908918708718f08f18608618308308c08b00028808818900028808808900004b00300018908918708718f08f18608618308308c08b00005104900008409308a08d089088086083,
    0x18d08d00000018808808f18908900000018d08d00000018808808f18908900000019309300000018808818908900000018808808f18908918508500000008808900000019309300000018808818908900000018808808f18908918508500000008808900006706305705302802702402301801701401300008a08d08908808c085083086,
    0x08c08a093089085088086,
    0x18908918808800000018a08a18708718508518408418208200000018a08a18708718308318508518408400000018808800000018d08d08418308308f00000018b08b08d08c00000018808818e08e18c08c09308d00007706005805402402300700008f08408e08508209108b08308808d09208c089086] = some [] := by
  decide +kernel

-- p = 37, a1 = 5, a2 in [7, 18], 20 certified tuples
theorem c11 : mainCheck2 37 5 7 12
    [0x18908918708718308318f08f18d08d00000018508500000018708700007907807100008d08908808408a08c08608e087090082,
    0x18408400000019009018208208f18508500007807200008d08908708e08308c08809208208a,
    0x18508500000018f08f18a08a09318b08b09108300004800d00008c09208609008208e08b087,
    0x18308300000018e08e18b08b18508518208208419009000006004800008908809108508609208e082087,
    0x18f08f18708718808818508518308318208209100000018508500000018b08b08e00006a06806100009208908309308c08608e08b087090082,
    0x19109118308300000018e08e18b08b18508508400006a06800008508309108c08908808a08609208e087082,
    0x19009000000018308309118208200000019309300000018308309100000018e08e00000018808809308300004c04a03002e02d00d00009208d08c08308f08a08208808e08b087,
    0x38418400028408400006801300018708718b08b18308318208218408400000018b08b00000018208200000018308300000018f08f18308318d08d08c00000018e08e00000018308318208209100000009008508200028308329209218b08a18609100028308329209208b18a08619100000a00600018808818208208318a08a09108600007607506605004f04d02a02200d00008f08c08d08908608509208208a08b08e088087,
    0x08709208608b09108a08208e,
    0x18408400007c00009108d08809208908708e08c08208a,
    0x18908918808818508518408400000018508500000018708700006005c04d00009108608908509208708208e,
    0x19009018208209108500000018608618508508d09318808808309100002a00d00009208f08908d08b08208608808a08e,
    0x18b08b00000019209200007a03400008b08408c08308809208d08708e08908a,
    0x19109100000018a08a00005e04d00009208508808d08708908b08a08e,
    0x38518500028508500004b02600018308318208218608618a08a18508500000018a08a00000018508500000018e08e18908918708718508518208209200007006e06c06a00009108f08d08908c08708609309008e08208b,
    0x18908918208218808818c08c18a08a18508500000018a08a00000018308300000018808808c00004003f02e01f00009108d08908c08708408f09308808e08208b,
    0x18308300000019309308f00000018e08e09108508200005004802200009308f08808309008908209208608508b08e087,
    0x18f08f00000018c08c18808818708718508518408418908900000018508500007003402400008209208808308e08a09108608b087085,
    0x18708700000019009000000018308300000018308308f00000018808800000018a08a18608609100028708709218918500038718719208908500003c02b00018808818a08a18408418e08e09208200006906806604804701601200008f08509308908209208308a08808e08b087,
    0x18708700000018408418308318208208f00000018808800000018808800007906806702800009208f09308309108908608708a08508808e08b] = some [] := by
  decide +kernel

-- p = 37, a1 = 6, a2 in [6, 7], 80 certified tuples
theorem c12 : mainCheck2 37 6 6 2
    [0x08709208308c089082086088,
    0x19309318408400000019309318408400002e02c00008b08d09208908608c083088,
    0x19109100000019109100000018908918608618308318208218408400000018908918608618308318208218408400000019209200000019209200007e07c05e05c01601400008408b08908208f08608d08309208c088,
    0x18d08d00038818800028808800007d00100018f08f18b08b18d08d18308318c08c18808800038818800028808800007b00100018f08f18b08b18d08d18308318c08c18808800000018808800007f07d07b07900008708908f09208c086082,
    0x08709208308f088082086089,
    0x18408418308300000018408418308300006e06c00008a08708908509208608c082,
    0x19209219009018a08a18308300000019209219009018a08a18308300000018d08d19109100000018d08d19109100000019209218d08d18408400000018908900000019209218d08d18408400000018908900007e07c06e06c06606506406300009208b08708c08f089082,
    0x19009000028c08c18500038c18c08500005800b00019309318708718508518308319009000028c08c18500038c18c08500005800d00019309318708718508518308319009000000019309300000018f08f18408418208219309309100000018f08f18408418208219309309100006005e05c05004e04c00008708409208308808f082089,
    0x28208200038218200005102e00018608618508518208218408418308300000018f08f18208218b08b18a08a18808818608608d00028208200038218200005102c00018608618508518208218408418308300000018f08f18208218b08b18a08a18808818608608d00000018308300000018608600000018c08c00000018c08c00000018d08d19109100000018d08d19109100007e07d07c07b07a07904d04b03e03c00008a08408c09208708f088089085,
    0x18f08f00000018908900000018f08f00000018908900004e04d04c04b00008708d08a08f08908308208c086,
    0x08708208c089088086,
    0x19109100018e00008e00004703400019309318608618908918208219109100018e00008e00004703600019309318608618908918208219109100000018408400000018d08d18808818308319309318f08f18408400000018d08d18808818308319309318f08f18408400000018d08d18408400000018608600000018d08d18408400000018608600007807607405805605403603503403300009208608208b08708f08308c,
    0x19109118708718308309018508500000018c08c00000019109118708718308309018508500000018c08c00002e02d02c02b00009208b08d08c08f089088083,
    0x19009000000019009000000018f08f00000018f08f00007e07c02602400008b08408d08208308f08c089086,
    0x19209200000018608600000019209200000018608600001e01d01c01b00009208b08f08708508608808c,
    0x18408409019309309118508500000018408409019309309118508500001601400008408d08c082092083089088,
    0x19009018208200000019009018208200005e05c00008b08208808508309208d08f08c089086,
    0x18508500000018508500000019009018b08b18408400000019209200000019009018b08b18408400000019209200000018f08f18c08c08908b18d08d08300000018f08f18c08c08908b18d08d08300003a03602c02a02802601901500008408c08308708609208208d088,
    0x19209218508500000018e08e18a08a18608618d08d00000018508500000019209218508500000018e08e18a08a18608618d08d00000018508500000018c08c18308300000018c08c18308300000018608618508518308300000018d08d18a08a18808818308318c08c08608900000018608618508518308300000018d08d18a08a18808818308318c08c08608900003c03b03a03803703602a02601a01901601500008b08908208608c08309008d087088,
    0x18208200000018208200000018508500000018508500000018c08c08918808808608300000018c08c08918808808608300000019209200000019209200007a07605a05604904501a01600008408308208f08b08c08509208808d,
    0x28708700038718700007b00500018a08a18608619009018d08d18b08b00000019209218908918808818608608300000018d08d00000018808800000018c08c08a08e08700007f07d07b07902300009108d08708c08608908809208f082,
    0x18a08a18808808e08700000018c08c18708709308418908908b00006300700009108d08809309009208c089086082,
    0x19009000000019309318508518308318908918208218b08b00000018408400000018308319309300000019209218608618c08c18908918808808300000018d08d09300006c05604803f03d01f00009108b08a08708e08d08409208f086089088082,
    0x18b08b18608618408418308300000018508500000018408419009000000018e08e00000018208200000018d08d00000018e08e18408418308309300007005604804704603f01f00008c08908309209008d08708608e08a088082,
    0x09108d08808308608c08908a087085092082,
    0x18a08a18208218908918f08f18708700000019009000000019309318208218e08e18d08d18a08a18908909100000018a08a00000019309309100000018a08a00000018508500000018408400000018308309300000018c08c18608609308300000008608c00007c06c05f05b05004c03602801f01d00d00008e08d08b08408f08c08508308708608908a082092088,
    0x19309318f08f18d08d18a08a18308300000018b08b08d08608900000018208200007c06104600009108d08608408b08c08908808708f082,
    0x18708700000018608618908908800000018808818608608300000018208200000019309319109108300000018208200007307106a06204e04600009108d08b08808909208c08708508f082,
    0x18508518e08e18408400000018908900000019309318408409100000018908900000018c08c00000018c08c18308309300006606504804701f00f00009209309008708b08d08f08c086089082,
    0x18308300000018408418308300000018f08f18e08e18508518308318908918208208400000018a08a00000019309300000018608600007e06e06605f05004f00008c08708509309208609008b08f08d089082,
    0x19209218208209100000018b08b00018500008500005400d00018408418508519009018c08c18308300000019009000000019309300029309300039319300004800d00019009018d08d18b08b18208209119309300000019109100000018308300000019309318608609118308300000018908900006806706005c05004c04003e02e02600009108608708408d08b08208908f088,
    0x19109100000019309318408408300000018908908400000019009000007004e04603c00008e08808708609108508408208b08f08d089,
    0x18a08a18908918608618208209100000018e08e00000018208200000019309318c08c18b08b18408418308300000019009000000019309300029009008d00039019018d00005801d00018808818708718208219309319009000000018408418608618c08c18208200000018308300038818818400028808808400007e05100018a08a18408419309318f08f09118308300006806706606005c05004c04603e02e00008e08b08309008608408c08d08a08908f088087,
    0x18308300000018608600008400018400005502e00018b08b18608618508518208218308300000019009018908918808818308318608608d00000018508500007e07d07a07902600009108f08408b08c08608a089088085087,
    0x18608618308300000018408400000018208200000019109100000019109118308300000018208200000018a08a18708718208208608908800000019109100000018508518208200000008508200007a07807207006e06605104002602200008609209008208b08908d08808a08508c08f08e,
    0x18408400000018508508200004002200009108d08808609008f08e08c08a087082092085,
    0x18f08f18708718908918a08a18208200000019309318408418a08a18708718208219009000000019009000000009100028208200009100038218200019100006104c03e01700018608618208218f08f18908918308309100000018a08a00000019209218208209100000018b08b00000019309300028f08f28c08c18500038f18f38c18c08500006804d00018b08b18a08a18508519309319009000000018308300000018c08c08600000018b08b09308608308c00007c07006c06005e05c03803703002c01e01d00d00008d08c08609208508908b08408708f088,
    0x18908918808818708718208200000018208200000018608608708a08908800000019009018b08b18608618208218408418308300000018c08c08608300000019009000000019309309100000018f08f00000018d08d09300000018b08b09308308608c00007c07a06106004d03c03002c00f00d00008a08708308e08608208c08908408f08b08509208d,
    0x08909008408c08e082086088,
    0x19109100000019309318908919109118408418f08f18d08d00000018408400028408418e00038418408e00004702600019109118608618a08a18408418208209000000018a08a08700000018a08a09000000018208200000018d08d00000018508519209208300000018608618508508318208208809200007006c06806405905405203b03903100008f08908508309308c08d08a092088086082,
    0x18e08e00000018608600007702700008708909309008d08a088086082,
    0x18808800000019009000007907400009008f08408308908809308a08208d086,
    0x18408400000019209209000000018508518408418f08f08308900004803400d00009008f08708408c08309308908a08208d088086,
    0x18b08b00000018308300000018408400028308309318a18808900028308319308a08818900001d00500018c08c18508508918808808b08308d00004003e03801900008b08f08908308d08409208a08e08608c088,
    0x18708700000019209200000018a08a00006b05202400008d08c09308308208908808708a086092085,
    0x18c08c18608618508518308300000018408400000018608600000018608618c08c08900000018c08c18608618a08a08908d00000008608c00003e03803701d01901500008b08908708408308d08c09008608e082088,
    0x09009308908a08308d08c086,
    0x18f08f00000018e08e18408409118708700007c03400008e08d08a082083092089088086,
    0x18308300000018408400002e02800009008b08e08408d09208308908608c088,
    0x18308300000018608618c08c08b18908900000018408400000018608618c08c08b00000018608618508518408418308300000008608c00000018308300000018608618c08c08b18908900000018408400000018608618c08c08b00000018608618508518408418308300000008608c00002e02d02802702602501e01d01801701601500009008e08c08608908308d088,
    0x28608608c00028608618c00004500d00018c08c18d08d18b08b18208218608608718808808f08900028608608c00028608618c00002500d00018c08c18d08d18b08b18208218608608718808808f08900004902900009308409208308d08808c086,
    0x19209200000018508509118608608309308900001400d00008d08408709208308208c089086088,
    0x19109100000018208200000019209218e08e18a08a18708718408418208200000018808808900000018308300000018408400007e07a07806905e05800008508f08b08e08908608408308d09208c088,
    0x19109100028a08a28408400038a18a38418400004303200018508518908919109118408418d08d18208200000018a08a00000018208200000018408400028408408300038418418300004701600019109118f08f18b08b18708718408409000000019209200000018508509200000018808809218408408d08908600000018708709018c08c08308800007807406c06a05805403c03903101900008d08a08808209308908608308b08508408708f08c,
    0x18408400008300018300006701600019109118608618708718208218408400000018208200000018208200000018908918608608308800000018608618508508318208200000019309318508508408318208200038418428408408300029309308209108400039319318219118400028408438418418300007807403803400019309318b08b18708718c08c08408600000019109100000019309318308318408419109118f08f18d08d09000000018f08f00000018d08d18408418208218c08c08808309200007807407206605905204604503803402a01900008909308b08808708308a08509208208f08d08c,
    0x18e08e00000019209200000019209200000019209218408400000018608600000018608618908900000018408419109100000018608600000008608900000018c08c18308308409308b00007f07e07c07607507105805705100700008408d08b08908a08709009308608308f088082,
    0x18408400000018508500009208f00019218f00006401700018f08f18708718608618308308400000018608600000018a08a18808808700000019109100000018508518308300000008608900000019309300000019309318b08b18a08a18608600007e07a07607507106806605104804700008808608508a08308f08b08c09008908d082,
    0x18e08e00000018608608900007c06100009309209008408c08a08308208f08808908d086,
    0x18508500000018f08f18e08e18608618308318208218408400000008708a08800000018608608900000018508518308308400007a07606906105600009209008a08508208808308b08408f08908608c08d,
    0x18e08e09100000018908900000019309318408418308300000018d08d09118308318c08c08608900005805601601500009008a08408708208b08c08308f08608908d088,
    0x18208200000018908900000019309308408300000019309318a08a18808808308608900007a06604604500009008a08508208308c08908408f08b08d,
    0x19209218d08d18908918608618408400000018608600000018508509200000018408400000018b08b18408409000000018c08c00028608618c18900028608608c08900001500d00018c08c18208218808808908608d00004003f03903002c02601900008e08a09209008708d08b08408609308f08308c088,
    0x18f08f08200000019209200000019209218308318608608d00000018a08a00000018508508200000018508509200007105a05903403201900009208a08409308908b08308f08c086088087085,
    0x19009000000018208200000018208200000018408400000018508500000018508500028c08c28608608300028c08c28608618300004500d00018c08c18708718208208608908800000018b08b00000018f08f08208500007c07a07606005a05604902001200009008a08408308b08608509208808e08f08d08c,
    0x18f08f08200000018c08c18b08b18708718808818508508600000018f08f09000000019209200000018508508208f00007104503402a02200008909308f08808e08208a08d08c092085,
    0x19209218708718908918608618408400000018608600000018b08b00000018f08f18508518308318908918408400000018c08c08608900000018c08c08608908a08d00000019209218308308608c00004003f02801e01d01900d00009208208d08609008709308c08b083088,
    0x18a08a08700000019109100000018608608708a08900000019109118e08e19309318b08b18508518308300000018c08c08608900000018c08c08618d08d08a08900029009008e18a18400039019018e08a08400004002f00019309318408409118808808208509200000018d08d18b08b08908608c00007907806905804d04901200d00009108608409008f08e08508209208c08b08308d088,
    0x28d08d00038d18d00003701c00018708718608618308318508518408400002e00008b08908f08809008a09308d08608c083,
    0x18208218f08f08e00000019209218508509100007903c00008f08a08409308d08208c083092089088086,
    0x19109100000018908918608608200000018608608708a08908800000018508500009218508c18928208200019208518c08928208200003202100019309318808818608608208509200007e07106105e01200008908608408f08b09008308c08a08d,
    0x18f08f18808808200029109100039119100005c00700018f08f18708718508518208219109100000018508500000008708a08908800000018508500000018f08f00000018f08f18e08e18d08d18508518308318b08b08400000019209200028f08f28908908518c08308200028f08f28908918508c18318200003101200018d08d18808808f18c08c08308200007105e05a05104e03c02c02a02200009308a08e08b08408308908808c08509208d086,
    0x19309318408400000018b08b00000019309318408400000018b08b00003803703002f00008908d08609009308b08c083088,
    0x19309318408409100000018c08c18a08a18508518408418608609118e08e00000018608618508500000018c08c08600000018308300000019209218308308608b08c00000019309318408409100000018c08c18a08a18508518408418608609118e08e00000018608618508500000018c08c08600000018308300000019209218308308608b08c00003002f02e02d02602502001f01e01d01601500009008b08608c08908d083088,
    0x18508519209208200028c08c08b09308300028c08c18b19318300004d00500018c08c18608608218d08d08a08900000018508519209208200028c08c08b09308300028c08c18b19318300002d00500018c08c18608608218d08d08a08900005904903902900008909208808609308d08b08c083,
    0x18408400000018308300000018608618508500000019309309118508508608900005805600e00d00008b08408208d08308c092086089087088,
    0x19309319209218908918608618408418208200000018608600006005f00008908609008408e08f08b08308d08c088,
    0x18908918608618308318208200000018908918608618308318208200000018308300000018c08c08600000018308300000018c08c08600000019209218c08c00000019209218908908b08608c00000019209218c08c00000019209218908908b08608c00007606e05605504e04d01601500e00d00009008908408c08b08f08308808d,
    0x09308b08c08900019318b18c18900006500500018c08c08718608608208908800009308b08c08900019318b18c18900005500500018c08c08718608608208908800006105100008f09208408308c08b08d,
    0x18208200000018808800000018408400000018308300000018508508200000018808808900000019209200000018508518d08d09008308208f00007e07107006e05a04502a02200009308408208f08b08308e08608908c08509208d088,
    0x18508508200000018f08f00000019209200000008519209208218f08f08300000018508508200000018f08f00000019209200000008519209208218f08f08300005a05204a04203a03202a02200008909008408308f08c08b08d] = some [] := by
  decide +kernel

-- p = 37, a1 = 6, a2 in [8, 9], 87 certified tuples
theorem c13 : mainCheck2 37 6 8 2
    [0x18d08d00000018808800009300019300007f00500018608618b08b18a08a18708718d08d00000018a08a18508519209218608618808818908908300009300019300007f00900018608618b08b18a08a18708718d08d00000018a08a18508519209218608618808818908908300000018a08a18808800000018a08a18808800000018e08e00000018e08e00007f07d07b07907707506b06702b02700009008b08708c08f092089082,
    0x19009000000018a08a18c08c18708700000019009000000018a08a18c08c18708700000018e08e00000018e08e08a08800000018e08e00000018e08e08a08800006c06b06806702b02902702500008608808f08e08b082089,
    0x18f08f18d08d18208218408408300000018f08f18d08d18208218408408300000018208200000018208200006a06604a04600009008c08708508a08909208e082,
    0x19209219009018d08d18308300000018a08a18d08d00000019209219009018d08d18308300000018a08a18d08d00000019009018a08a18808800000019009018a08a18808800000018708700000018708700007c07b07807703b03701b01700009008c08f08708b089082,
    0x38518500038518500028508500028508500005c05800900500019309319009018a08a18308300000019009000000018708700000019009000000018708700000019309300000019009018308318408418208219309309100000019009018308318408418208219309309100000018e08e08a18808818708700038418418d08c19219000008439319318718308200018429309308708318200028408408d18c09209000006005805004800018908918408418708718f08f08a08800000018e08e08a18808818708700038418418d08c19219000008439319318718308200018429309308708318200028408408d18c09209000006005c05004c00018908918408418708718f08f08a08800006005c05b05805705004c04801b01901701500009208708d08f08b082089,
    0x18308300000018608600028208208400038218218400005502e00018608618508518408418208218308300000018b08b18908918808818308318608608d00028208208400038218218400005902e00018608618508518408418208218308300000018b08b18908918808818308318608608d00007e07d07a07907607500008a08809009208b089085087,
    0x18d08d00028c08c00028c08c00038c18c00038c18c00007506d01100900018f08f18d08d18908918808808300038818800028808800007700100018b08b18708718d08d18308318a08a18808800000018808800038818800028808800006f00100018b08b18708718d08d18308318a08a18808800000018808800007f07d07707506f06d00008908f08e09208c086082,
    0x18a08a00000018808800000018a08a00000018808800003703502f02d00009208f08a08408908e088086082,
    0x18a08a18508509118908908700000018a08a18508509118908908700001300b00008908e08a09208608c082,
    0x28708700028708700038718700038718700006f05f02101100018d08d18a08a18808818708700000018808800000018d08d00000019209218908918608618808808300000018b08b00000009018a08a18d08d18b08b00000018d08d00000019209218908918608618808808300000018b08b00000009018a08a18d08d18b08b00038818828808808600028608618d08800038618608d18800028808838818818600007f07d05f05d00018608618208218b08b09018c08c08e00038818828808808600028608618d08800038618608d18800028808838818818600007f07d06f06d00018608618208218b08b09018c08c08e00007f07d06f06d06b06305f05d05b05302301300009108b09208908f08c086082,
    0x19209209000000018508518b08b18e08e09008700000019209209000000018508518b08b18e08e09008700028a08a08800038a18a18800003d01f00018908919309318408409018808808e00028a08a08800038a18a18800003d02f00018908919309318408409018808808e00006406305405302301300008e08808f08b082086089,
    0x18d08d00000018808800038818800028808800007f02100018b08b18a08a18808818708718d08d00000018f08f18c08c18908918608618808808300038818800028808800007f04100018b08b18a08a18808818708718d08d00000018f08f18c08c18908918608618808808300007f07d05f05d03f03d00008b08609108a08f08e08c082,
    0x18d08d00000018308319209218908918808818608600000018708700000018e08e08700038818809300028808819300003f00100018f08f18c08c18d08d18308318b08b18808800000018808800007f07d05f05303f03d00009208d08c09108a08909308b09008808e082,
    0x38718700028708700004103f00018a08a18d08d18b08b18808818708700000018808800000018d08d00000019209218908918808818608608300007f07d03f03d00009309108b08708f08a08908e09208c086082,
    0x18d08d00000018308319209218908918808818608600000019209219009018a08a18308300000018608600029109100039119100007f04100018c08c18b08b18808818708718d08d00000018808800000018708700000018c08c18608618b08b08d18708709300007f07d07806d03f03d01f00f00009109008d08b08a08308909208408f08e08608c082,
    0x09300019300007f00100018608618a08a18d08d18b08b18708700000018308319209218908918808818608600000019009000000019209209000000018e08e08700000018208200000018d08d00000018808800007f07d07805405305203f03d00009109008c08a08309208608408f08808e089082,
    0x38718700028708700004103f00018b08b18d08d18a08a18808818708700000018808800000019009000000019109100000019309318608618908918708718408419109100000019309318208218308319109119009018a08a18408400000018408400000018208200038618608909008c18800038828818808818718f18d00038828818808808708f08d00028608618919018c08800007f07d03f03d00018b08b18808818208209008e00000018d08d00000019209218908918808818608608300007f07d07807006c06806404a04303f03d00009109308b08308d08409208c086082,
    0x18d08d00000018f08f18c08c18908918608618808808300000018308300000019009008300000018808800000018f08f18d08d18908918208218408408300000018208208400028c08c00038c18c00007f04100019109118a08a18808818708718d08d00000018808800000019109118508508e08a08700007f07d07807607506a06203f03d01300009308508308f08a08808908e09208c086082,
    0x09300019300007f00100018b08b18d08d18a08a18808818708700000018808800000018308300000018808818608618508518408408300000018908900000018a08a00000018808818508508300000018208200000018d08d00038818800028808800007d04100018f08f18d08d18c08c18908908318808800007f07d07806e06a05805604603f03d00008508308b08609208908f08e08c082,
    0x18708700028c08c00038c18c00005402500018e08e18608618408418a08a18708700000018908900000018a08a00000018d08d18a08a00000018608608c08a00007f07806903f03d03500009109008f08409308a08908b08608e088082,
    0x19009000000018e08e08700000018608608c08a08800007407301500009309008708409208e08c08f083088082086089,
    0x18500008500005400d00018408419009018708718508518308300000018708700000019009000000019309300038f18f18400028f08f08400004e00b00018c08c18d08d18408418208209119309300000018a08a00000019309318a08a18708700000018808800000018908918808818408418308309308d00006005f05805004803801f01d00f00009008b08a08608308d09208e08208f089088084,
    0x19009018708719109118308318e08e18a08a00000019009018708719109118308318e08e18a08a00005803800008b08608208f08808e084089,
    0x18a08a00000018808800000018a08a00000018f08f09100000018d08d00000009118f08f18a08a00000018f08f18908918408409018808808e00000019209209000000018e08e18a08a18c08c08700000018608608c00005f05d05805004f04804303403301500009309108c08b08a08508308209208f08d08e088089086084,
    0x19109118908918c08c18a08a18408418308300000019009018c08c08300000018808808c00000019209209018208200005805605502400009308408f08a092083082087088086089,
    0x19009018e08e18408418a08a18708718308300000019009000000018508519009008700000018a08a00000018808808300000018608618208200000018d08d00000018f08f08318808800007807407305805604601f01d00009208a08308208c08608b08f08808408e089,
    0x18b08b18308319109108d00000018708700000018b08b18308319109108d00000018708700002f02b01f01b00009108909208e08708a08c082,
    0x29009008608200039019018618200005b01000018608618508518208219009008300009308700019318700007f04100019109118908918708718608608d00000018708700005603f02f00009108d08908309008708509208608a08808e082,
    0x18308319309308d00001f00009308708908808e09208a08608c082,
    0x18308300000018b08b18908918808818608618308308d00028208208400038218218400005902e00018608618508518408418208218308300000018608600000018f08f18308318b08b08d00000018d08d00000019109108d00000018608600000018608618308309208508200000018708709300007e07d07607504f04003f03d02200f00008e08d08b09208408608c08508a089088087,
    0x19109100000019009018408419209218808818608600000019209209018208200000018a08a18508509108700000018708709009208508200000018308319309308d00004003802402302201f00009008209208608308708e08a089088,
    0x19009000000018d08d18408408300000019109119309318a08a18608618808800000018e08e09018208200000018208209108e08a08700000019209218e08e09008200007805603802402302200009108a08808708d08408208c086092085,
    0x19209218e08e09018c08c08200000019209218e08e09018c08c08200004202200008c09208908808a087085,
    0x18408408300000018208200000018808818508508318208200000018608619209208308508200007606604604200009008f08d08e08b08a08508708608908209208c,
    0x18d08d00000019109118f08f00000018d08d18408408300000018608608c00000018a08a00000018a08a00000019209200006f06804604502f02801400009308508409208308708a089088086,
    0x19109118d08d18a08a18308300000019009019209200000019009018a08a18d08d00000019109118d08d18a08a18308300000019009019209200000019009018a08a18d08d00000018b08b00000018b08b00007807407307006c06b03302b00008d08708c08f08b089082,
    0x19009000028f08f00038f18f00005400500019009018b08b19109118208218f08f19309300028f08f00038f18f00004c00500019009018b08b19109118208218f08f19309300000019309300006005805004800008808f08d08b082089,
    0x19109118d08d18a08a18308300000019209218308300000019209219109118608600000018208200000019109118d08d18a08a18308300000019209218308300000019209219109118608600000018208200007006e06606206005e05605200009108908b08708c08f082,
    0x18a08a00028208208600038218218600004b02800018608618208218508518308318a08a00000018408419009018e08e18708718208218508500000018708700000018508500000018f08f00000018f08f18208218e08e18708718c08c08a08600000019209219009018308300007006e06c06b06a06606506000009209108d08c08a08308709008808909308e08b082,
    0x18908900000019109118d08d18a08a18308300000018708709008408b00007106001300009209008e08408709308b08f08c089082,
    0x19309318f08f18d08d18a08a18308300000019109118a08a00000019109118508518308300000018f08f00000019309318f08f18d08d18a08a18308300000019109118a08a00000019109118508518308300000018f08f00006005004e04604003002e02600008308208908f08c08b087,
    0x19009000000019109118d08d18b08b18408400000018408400028c08c18500038c18c08500005c01500018408418808818708718508519009000000018c08c00000018f08f18408418708709018c08c08500000019309300000019109118d08d18a08a18308300006005805405004e04a04804000009209109008a08708308b08d08e08208808408f089,
    0x19109100028308300038318300004703600018608618908918408418208219109100000018908900000019309318b08b18208209118908908e00000018808818308319309318f08f18b08b18408400000018408400000018f08f00000019209219009018d08d18308300007807407306305805404804000009209109008f08d08208a08308509308708608c08b,
    0x18308300000018d08d18a08a18c08c18908918808818608600028208208400038218218400005902e00018608618508518408418208218308300000018608600000018208200000018808800000018808818608618908908318208208400000019109118d08d18a08a00007e07d07607507205d05204000009209109008f08d08308c08a09308808b085089087,
    0x18f08f00000019109118d08d18a08a00000018908909208508200004604002200009208308608508908e08208708f08c08b,
    0x19309319109118708718208218408418308300000018408400000019109100000018208200000019009000000019109100000019309319109118b08b18908918708718408409000000018708718508509108f08200007807406806604003803402200009108308209208f08508d08908e08609308c08b,
    0x18500008500004c01500019009018c08c18408418a08a18708700000019109118208219309318f08f18408400000019009000000019309300000018a08a00000018d08d08a00000018908900000018808808c00006005805004804003d03501d00009209108f08a08d08408308e08209308b089088,
    0x38518500028508500005c00500019009018408418808818708718508500000019309318d08d18b08b18408409100000019009000000019309300000018f08f08308c08800006005805004800d00009209008c09308408b08f08d082089,
    0x38518500028508500004c02500019309318308319009018a08a18508500000018c08c18308318408419309318d08d18208209100000018b08b00038518500028508500004c01500019309318308319009018a08a18508500000018c08c18308318408419309318d08d18208209100000018b08b00000019009000000019309300000019109118a08a00000019109118a08a00007006806306005805305004803002000008d08208b08308908708808f084,
    0x19009000038f18f00028f08f00038f18f00028f08f00004504402502400019309319009018b08b18208209100028f08f00038f18f00004c00500018908918c08c19009018708719309318308300000019309300028f08f00038f18f00002c00500018908918c08c19009018708719309318308300000019309300007006805004803002800008b08208808f08d084089,
    0x18208219009018708700000019009000000019309318408418f08f18208209100000018a08a00000018a08a09100000018908908e00000018f08f00028c08c18500038c18c08500006c04500018a08a18408418508518308319009000000019309300000019209218608608808308c00007307006806005805304803002800d00009108608508308209308b08808d08f089084,
    0x19009000000018308300000019109118d08d18b08b18408400000018808808c00028f08f18500038f18f08500002c00500019009018808819109118508519309318708700000019309300007006e06804d03002800009008f08d09208b08308508708a093088089,
    0x38518500028508500006c00500019009018708718408418508518308300000019109118208218f08f19309318408400000018808808300000019009000000019309300000019109118a08a00007006804603002802000008c08708608308208508808e08408d08f08b089,
    0x19109100000019109118a08a00000018f08f00000019109118a08a00000018f08f09100000019209208318608608c00007806806603002800d00008309308209108508608408f08d08b089,
    0x18308300000018608600008400018400005902e00018808818508518408418208218308300000019209218e08e18a08a18c08c18808818608600008400018400005903600018808818508518408418208218308300000019209218e08e18a08a18c08c18808818608600000019209218608600000018508500000019209218608600000018508500007e07d07607506e06d03603202e02a00009108f08b08908a08c085087,
    0x08400018400005902600018c08c18908918608618408418308300000018608600000018f08f00000018308300028608600038618600007d01100018b08b18a08a18808818308308d18608600000019209218608600000018508518208219209208a08600000018508500000019109100007e07d07606e06d03603503203000009209108e08c08308a09009308b089088087085,
    0x28208200038218200005902600018808818508518f08f18408418308300000018d08d18b08b18908918808818608600000018308300000018608600000018508509200000019109118d08d00007e07d06e06d03903000009208f08e08b08508408809308208a08c089087,
    0x28208200028208200038218200038218200006905902601600018608618508518308318208200000018608600000018308300000018c08c18a08a18808818308318608608d00000018f08f00000018308300000018c08c18a08a18808818308318608608d00000018f08f00000019309309118508500038328318308300038818808608300028808818618300038328318308300007e07d05e05d00018808818708718f08f09118908908500000019309309118508500038328318308300038818808608300028808818618300038328318308300007e07d06e06d00018808818708718f08f09118908908500007e07d06e06d06605e05d05602602201601200009008f08c08a08b089088087,
    0x28208200038218200006901600018b08b18608618508518308318208200000018608600000019009000000018f08f18408418208219009000000018708700000018308300000018c08c18a08a18908918808818608618308308d00000019109100000018608618508518808818708719009018408419309300000019309300028308308c09118918600038618638518538318308218b08300028608628508528308318208b18300038318318c19108908600007e07d05e05d00018408418608618708709108500007e07d07006806305e05d04003002802200009008f08d08408309308a089088087,
    0x08400018400006901600018608619109118f08f18308318208200000018d08d18b08b18908918808818608600000018308300000018608600000019109100000018a08a09100000018708700000018508508200007e07d05e05d04003403303200009209109008d08908a08809308b08608c087085,
    0x18308300038918900028908900038918900028908900005504903502900018c08c18b08b18608618308308d00028608600038618600004901600018408418d08d18308318208218908918608600000018608600028608600038618600002901600018408418d08d18308318208218908918608600000018608600007e07d05e05d03e03d00008c08b08a088089085087,
    0x18308300000018608600028908928208200038918938218200002901600018d08d18608618308318208219209218f08f00028608618a00038618608a00006905500018c08c18b08b18908918308318608608d00000019009000000018f08f00000019109100000019309309100000018b08b08d08a18708708e00000018e08e09118608609208208500007e07d03e03d03002802001401301200009209008f08e08808a08508209308908608b08c087,
    0x18208218f08f18a08a00000019009000000018d08d18408408300000019109100000018a08a09109018e08e18508508200007504002e02001200009309108e08a08808f08408d08908208c086092085,
    0x19009000000019109100000018f08f00000018d08d18a08a00000018b08b18a08a18508518408418308319009000000018308300000018b08b08d18608608f08308c00000019309318408418208219009018a08a18708709100000018a08a09100000019309300007807006e06d05805604503803001800008f08d08708408308a08609208b085093089088,
    0x18208200000018808800000019109100000018f08f00000019209200000018d08d18408418208208f08300000018b08b08d08c00000019309309100007e07506003802a02602501800009108f08e08308208b08d08a08c093086085088092089,
    0x08908300018918300006f02600018608618908918408409118f08f00000018f08f18208218b08b18908918808818a08a00008908300018918300006f02a00018608618908918408409118f08f00000018f08f18208218b08b18908918808818a08a00004c04b04804700008f08908308e08d08a08208c086,
    0x18408418e08e18a08a09308d00000018408418e08e18a08a09308d00000b00700008908208c088086,
    0x18f08f18d08d18808818408418208209018a08a00000018f08f18d08d18808818408418208209018a08a00005404c00008309308909108208f08408d08c086,
    0x19109100000018908900028408418e00038418408e00004303200019109118608619009018a08a18408418208200000018808818308319309318f08f18b08b18408400000018408400000018608608900007807707405805403500009108b08308f08d08a08e08209208408608c,
    0x19109100000019309318608618708719109118408418208209000000019309318f08f18908918408418308319109100000018908900000018408400000019009000000018b08b00000019209218708718b08b00000019209209000000018f08f18808808308b08d08900007807405805705404003f03d03c01500008b08308208d09309208808a08e08408c086,
    0x18708700000018b08b18808818508518408418308318f08f08700000018808800007c03d03900008c09008408308909308d08a088086082,
    0x19309309100000018d08d18908900000019009018308318208208f00000019209200000018608600000018d08d18a08a18908900000018608609208c00000018408408d08f08900004804704603c03501d01901500009109008b08908408a09308308d082088086,
    0x09308908a08308d08c086,
    0x18e08900008e18900006703200018f08f18d08d18a08a18908909100000018908900038a28a18a08a38218228208200038a28a18a08a38218228208200007c05100018b08b18408418308319209209000005805702c00009108a09309008809208908308f08d08c086084,
    0x18528f08f08c00008538f18f18c00006c04100019209218a08a18208218308318508518408409000000018608609208c00018528f08f08c00008538f18f18c00005c04100019209218a08a18208218308318508518408409000000018608609208c00002c02901c01900008208a08908309308808608d084,
    0x18808818308308f08900000018808818308308f08900004502500008a09308408308d08c086,
    0x18f08f00000018d08d00000019309309109018a08a18408400006806702400008d08c08308209308a089088086,
    0x18508500000018a08a18808818508508700000018708700000018208200000018908900028f08f08c00038f18f18c00007c02100019209218a08a18408418308319009000000009118f08f18e08e18408400007e07d07c07606605c02400009309209108e08408b08908f08308d08c086,
    0x18a08a09118708700000019009018608618908918508518308318d08d00000019109118908908d00000018608608900002402001f01d00008f08b09208408d08a08708208608808c,
    0x18308300000019209200000018a08a00000019009018b08b00000019209200000018308319309318908908d00000018808808900005e05a02402001c00f00d00009308e08408d08a08209208c088086,
    0x19209218608618c08c18508518308300000018908908f18308308d00000018608608c00000018608600000019209200000018608618c08c08d18a08a08900005e04d04901d01c00d00008b08509309008408d08908308208608e088,
    0x18e08e18408400002c00008908809308208a08d08c086,
    0x18b08b00000018308300000019309319209209018408400005805601400008308d08908708409208c086088,
    0x18608608c00000018608608c00000018508519309309018408400000018508519309309018408400005104901400c000082084086093083089088,
    0x18808808900000018a08a18e08e18408400000018808808900000018a08a18e08e18408400002502401501400008209308408d08808508c086,
    0x08f08218508519209208408300000008f08218508519209208408300004202200008c087089088086,
    0x18208200000018508500000018708718208200000018a08a00000018808800028e08e08c00038e18e18c00007c03100019209218608618308319009018408400000018808808218608608508408300007e05e05c05405204c04200009108508f08b08708208308908808d09208c086] = some [] := by
  decide +kernel

-- p = 37, a1 = 6, a2 in [10, 18], 50 certified tuples
theorem c14 : mainCheck2 37 6 10 9
    [0x28308300038318300004303a00018408418608618208219109118a08a00028308300038318300004303600018408418608618208219109118a08a00000019109100000018908918208219309318708718408418308309000000018908918208219309318708718408418308309000000018408400000018f08f00000018f08f00000019009019209200000019009019209200007c07807405c05805404a04603c03800008708308f08d08c08209308b086,
    0x19109118a08a00000019109118a08a00005c05800008308c08b08908f08608d084,
    0x18808818308318208200000018808818308318208200006a06600008308f08908408c08b08d,
    0x28408400028408400038418400038418400005304b03202a00019109118608618908918408400000019109100000018208200000019109100000018208200000018408400000019309318f08f18708718308318408409000000019309318f08f18708718308318408409000000018408409218608618208200009328408418d08708200039319318908a19118400029309308918a09108400019338418408d18718200007c06c05c04c00019309318c08c18808818208209218b08b08600000018408409218608618208200009328408418d08708200039319318908a19118400029309308918a09108400019338418408d18718200007c07405c05400019309318c08c18808818208209218b08b08600007c07407206c06a05c05404c03203102a02900008a08208308b08f08708c,
    0x18808818308318608618508518408409200000018608600000018608618208218e08e18a08a18708718508500000018508500000018708718408418f08f18608600000019109100028708700038718700005c03300018d08d18308318508518208209219109100000018a08a00028a08a18d00038a18a08d00006703400018608618308318208218a08a18508500000018808800007d07907807607106c06a05805603d00009108808708e08a08408f09008b08308c093082,
    0x28308300038318300004303a00019109118708718608618908918408400000018a08a00000018e08e18708718308318508518208218a08a00000019109100000018408400000018c08c00000019309318f08f18b08b18408418308309000000019209200000018608618408418e08e18708718a08a18208218508500000018508500028408428308318908719100029109108f09208b18400039119118f19218b08400038418438318308918709100007c06c05c04c00008a18208218c08c09208600007c07807606c05c05504c04003803603100008a09008e08209108508c08309308b,
    0x19109100018e00008e00005303a00018608618908918408418208219109100000018408400000019309318208219109118b08b18408418308309000000018608600007c06c05c04c03900009208e08708608208f08408b09308308c,
    0x19109100028408400038418400004302a00018708719009019109118208218b08b18408400028408400038418400004301a00018708719009019109118208218b08b18408400000018408400007c06c05c04c00008608f08709308b08308c,
    0x19109100000019309318b08b18708718408409000000019109118708709018208200038b18b00028b08b00006303a00018a08a18608618908918408419109100000018408400000019009000000019209209000000018408400000018c08c08500000019109118408408d08608900007c06c06605c04c04003002c02601900009008e08808d08708b08609308408308f08c,
    0x19109100028b08b00038b18b00028b08b00038b18b00004a04302a02300019109118f08f18708718408409000028408400038418400004301a00018508518908919109118208218b08b18408400000018408400028408400038418400002301a00018508518908919109118208218b08b18408400000018408400007c06c05c04c03c02c00008a08708609308b08308c,
    0x08e00018e00005a02300019109118e08e18b08b18408418208200000018208200000018408400000018408418308318208200000018608600000018908918608618d08d08408300000019109100028408400038418400006c04100019309319109118708718308309018408400000019209200007c07a06c05a05904a03c02c02000009209108f08d08808308a08708508b09308c086,
    0x28308300038318300006301a00019109118608618908918408418208200000018408400000019109100000019309318b08b18708718308318408409000007c06c03c02c00008e08d08a08908f08708208608309308b08c,
    0x19309319109118608618708718408418208200000018208200000018408400000018908900000019009000000018608618508508408300000018d08d18a08a08308808608900000019109100000019309318e08e18908918308319109118408400000019209209000007c07606c06a06004a04903c02c02000008a08809308408308908608e08b08f08d08c,
    0x18608600000019009000000018c08c18808818308319009008500000019109118808818708718508518408400000018e08e18a08a00000018908900000018808800007905805604003d03901d00009108d08b09008f08a084082089093088083,
    0x19209200000019109118508509000000018a08a18e08e19309318d08d18408400000018d08d08a18908900000018c08c08a08d08608900000018608618308309208c00004002802001d01900d00008d08a08608409108208c08b093088083,
    0x19009000000018808808a18908900000018808808a18d08d08408608900000019309309100000018408418308309109019309308208f00000018308318608609208c00007804d04902402200d00008908208508608409108309308c08d08b,
    0x09309209109008408908f08b08d08608c083,
    0x18508500007e00009108a08408b08f08308c08908608d,
    0x19009018508500000019009018508500003803000008d08908f08c08b093088083,
    0x18608618308309218b08b08c00000018608618308309218b08b08c00002501500008b08408f08d089088083,
    0x18d08d18808808a08900000018d08d18808808a08900004902900008f09308b08d08608c083,
    0x18c08500008c18500006103800018a08a18508518408418308309000000018308300028a08a08908400038a18a18918400003701e00018608618908918408418a08a09100005805602c00009209008b09108c08a08d084089083093088086,
    0x19009018e08e09100002c00008e08908f08408608309308d08c08b,
    0x19009018208200000019009018208200000018308318608609208c00000018308318608609208c00007606e01500d00008508308f08908408b08d,
    0x18f08f18308308a08808900000018f08f18308308a08808900006105100008f08408308c08b08d,
    0x18208200000019009018708718208218c08c18808800000018908900000018f08f00000018508509018d08d08408308208f00007e07d05203402200009209108e08508b08a08408309308f08c08d089086,
    0x18f08f00000018f08f18908908519309308408300000018f08f00000018f08f18908908519309308408300005204203202200008908408308f08c08b08d,
    0x19109100000019109118908918208200000019109100000019109118908918208200000018508500000018508509208600000018508500000018508509208600003c03a03803601a01901601500008808608b08708f08508c,
    0x18408400000018408419209200000018608609200000018508500000018508509218608600000019109100000018508509200000018a08a00000009218608618508518208200007e07d03d03a03903803602c02a00009108409008f08708608a08308209308c088,
    0x19209200000018608600000018c08c00000018a08a00000018a08a18908918208200000018508500000018508509208600000019009018408419209200005e05d04d03c03a01a01901800009109008a08708308c08b086088093085,
    0x19109100000019009018408400000018508509200000019109119009018d08d00004003001d01800009208f08708d08b08408808a08209308608c,
    0x18a08a09100000018f08f18908918508509108200000018a08a09100000018f08f18908918508509108200029209208608300039219218618300005d04e00018c08c18408419309309118608608500029209208608300039219218618300005d05600018c08c18408419309309118608608500003403202c02a01200a00008508608f08b08708808c,
    0x19209200000018608600000018408409000000018308300000018a08a09100000018f08f18508518a08a18908908200000019209200000019209209018408400000018c08c18408419309309118608608500000018808808900005e05d05805602c02a02001801200d00009209008f08e08908408d08708a08b08308508609308c088,
    0x19109119009018208218508519209200000019109119009018208218508519209200003002000008a08808709308b08608508c,
    0x19209200000018608600000019209200000018608600004e04d02e02d00009208b08a09308c087088086085,
    0x18708718608618508518408418208200000018a08a00000018508508200000019209200006005c05a01000008d08a08708f08808208908608509308b08c,
    0x18208200000019109118f08f18c08c18a08a18708708200000018308300000018708718608618508518408418208200000018508508200000019009018408400000008808900000019209200000019209200007e07906e06005a05004502e01000008a08e08d08309208f08208b08908508808609308c,
    0x18c08c18608618408408d00000018b08b18608608f08d08408c00000019209200000019309300000018c08c08608d08a08900004d04502001400d00008d08708409008208b089093083088,
    0x18208219209218c08c18908918608600000018c08c18608618d08d08400000019109100000018808808a08900000018c08c00000018d08d08418308308f00000018b08b08d08c00007d06505c04502e02602500009208908e08209109008d08c08608308b085093088,
    0x38b18b08900028b08b18900003701a00018608618908918a08a18408409100003000009208f08b09008c08408d08a089088086093083,
    0x19309319009018c08c18908918608608200000018508500000018808800007905e05600009309108f08508208b09208a08308d08c089086,
    0x18408418308318908918708718608609118508500000018408418308318908918708718608609118508500001c01800008d08c08b090087084089093083088,
    0x18608618d08d08b08c00000018608618d08d08b08c00005104900009208409308d083089088,
    0x39219228508508400039219228508518400002b00e00018608618208218e08e18a08a18908919309309100000018808808a08900039219228508508400039219228508518400001b00e00018608618208218e08e18a08a18908919309309100000018808808a08900002802501801500008709208c08d084088086093083,
    0x28208200038218200007103c00018a08a18508518308309018408400000018f08f18708718408418308318608618508500028208200038218200007105c00018a08a18508518308309018408400000018f08f18708718408418308318608618508500004c04a02c02a00008d08c084083087092085089088,
    0x18f08f18c08c19209218908918608608200000018208200000018a08a00000018908900000018b08b09000000018c08c00000019309300007d06005805602c02a00800008408f08509208608908d08308b09308c088,
    0x29009008b00039019018b00005602e00018b08b19209219109118708718608618f08f18808808200029009008b00039019018b00005a02e00018b08b19209219109118708718608618f08f18808808200000018908918808808200000018908918808808200000019209218c08c00000018d08d08b08c00000019209218c08c00000018d08d08b08c00007907505a05602a02902602500008b08608509308f08c08409208308e08d089088,
    0x08808900000008808900005104900008f08408b08508309208d08c086,
    0x18208200000019009008200000018208200000019009008200000019309300000018508518c08c08219209208308f00000019309300000018508518c08c08219209208308f00007006e06005e02402201401200008b08308d09109208c085093088089086,
    0x18208200000019009008200028a08a08400038a18a18400005b01000018d08d18c08c18608618408418308308200000018908918808800028d08d08408300028d08d18418300005101200019309318c08c18808808219209208500000018208200000019009008200028a08a08400038a18a18400003b01000018d08d18c08c18608618408418308308200000018908918808800028d08d08408300028d08d18418300003101200019309318c08c18808808219209208500006005e05604a04204003e03602a02200008508408308e08f08908608b09208d08c] = some [] := by
  decide +kernel

-- p = 37, a1 in [7, 18], 86 certified tuples
theorem c15 : mainCheck 37 7 12
    [0x18e08e18b08b18908918408409100000018908900000018a08a00000018908900006c06b05604c00009108808b08408e08d08c08a087086089090082,
    0x28408408200038418418200007900e00019009018808818508518408418f08f00000019009000000018408400000019009000000018408418b08b08300000018208200028208209008628808808e00038218219018628808818e00006302100018708708c18608608418908908b00000019209218408408e00000008509208808700007607206c05604c04404303303100009209109308c08e08d090088087089086082,
    0x28908908200038918918200005901000019009018c08c18908918608608300005800008d08908509108c09208608a08808708e082,
    0x18b08b18408400007a00008308d09208908808708208c08a,
    0x28408400038418400005601c00018b08b18508518408419109118608600004f00008908208e08c08d09009208808508a087,
    0x19009018208208f00000018e08e18408400007a03400008708408e08d08308908c08208a088092086,
    0x28208200038218200004902800018e08e18c08c18a08a18608618308300000018a08a00000019209218908918e08e18208218508500000018508500000019209218308300000018208209100007006e06c06a05e04400009108c08409308908608f08808e09008b087082,
    0x19209200000018508518e08e09100000018b08b08e00000018a08a00007c06406305e00008c08a08808409208608e08908708b090082,
    0x19009000000019309309118208200000018c08c18808818a08a18308300000018a08a00000018308300000019309309100000018408418908918208200000018608618a08a08c00004e04604003f03002802401f00009108e08d08308f08208908409308708b088,
    0x18608600000018608619109100000018208209100000019009000000019309300000019309309118208200000019309309118208200000018308300000019309309100007807406404e04804604403002800008d08608c08308b08209008a08f08e088087,
    0x18308300000018d08d18608600000018308318d08d19209200000018508509100007006f02e02400009108c08b09208e08609008f089088085087,
    0x18f08f18c08c08400000018e08e18c08c18b08b18608618408408300003403000009008c08609208808f08a08709108208e085,
    0x18208200000019009000000019109100000018908900028208200038218200006103800018f08f18908918608618308309100000018a08a18f08f18208200000019009018608618508518308300000018308300000018c08c18d08d08600000008309300007606606005f05805602601801700700008d08a08308f08c08e08508409308708b088,
    0x18908900000018908900000018708700000018708700003d03b02d02b00008609108a08909208708208e,
    0x18308300000018308300000018908900000018908900007e07c01d01b00008c08808b08a09208908708e082,
    0x18c08c08d18808818a08a18508509309100000018c08c08d18808818a08a18508509309100000d00b00008608908509208708208e,
    0x18a08a00028208200038218200004902600018a08a18708719209218908918208218508500028208200038218200004902400018a08a18708719209218908918208218508500000018508500007006e06c06a00008f09008708908208b,
    0x18d08d08a00000018d08d08a00000018608608a18808818708700000018608608a18808818708700028308309319000038318319309000005004400018b08b18508518f08f18e08e08a08800028308309319000038318319309000005004600018b08b18508518f08f18e08e08a08800003d03b01d01b00d00b00008809308708208908408b,
    0x08f09009208908b08508e087,
    0x18508519209208908700000018508519209208908700002902500009108609208808a08208e,
    0x19209218908909108508700000019209218908909108508700002902500008908809208208c08a,
    0x18808818608618408408300000019209219009018708718608618508508318408400000018808818608618408408300000019209219009018708718608618508508318408400000018508519309300000018a08a00000018708708500000018a08a18808808508908700000018508519309300000018a08a00000018708708500000018a08a18808808508908700005c05a05805604c04b04a04904804704604500008d08908608508709208208e,
    0x18d08d00028608600038618600004d02400018d08d18c08c18a08a18508518308300000018508500000018a08a00000018e08e18308318a08a18708718508518208209200000018308300000019209218908918608618d08d18308318808800000018c08c18908918808818708718608618d08d00000018b08b00000018808800038a18a08708318208500028508538218208f08918a00038518528208218f18908a00028a08a18718308218500007006e06c06a00018608618508518b08b08309300007f07006e06c06a06005f03f03501f00700008d09208c08608a08809008b08e082,
    0x18d08d00000018308300000018c08c00000019009018f08f18c08c00000019009018608618d08d18b08b18808808300000019009008300000018a08a18908918808818708718608618d08d00000018708700000018908909218508508c08a08700000018808800007f07c06c06a05f05c03f02f02901f00009208c08708608a09008509108909308808e082,
    0x19209218908918608618d08d18808800000018d08d00000018908900000018308300000018d08d00000018808800000018908918608618d08d18c08c18708718808808300000018f08f18408408d08908b00007f07707506005f03f01f01500009208d08b09008908408a08709308e08608c082,
    0x18a08a18708718608618d08d18b08b18808800000018308300000018408400000018d08d00000019009008300000018808800000018708700000018708718408409208800000018d08d18a08a18908909208e08508700000018a08a18908918708718608618d08d18808800007f07c07605f05c03f03d03902901f00009108509208809308e08708908a08c086082,
    0x18a08a18708718908918808818608600000018a08a00000018808800000018f08f18d08d18808818508518408408300000018408400028908908200038918918200006d02800019009018c08c18608618508518808808300000018f08f00000018608618508518f08f18708700000018d08d00038d18d09100028d08d19100007f06100018d08d18c08c18b08b18708708318808800007f06c05f05805604c04804703f01f00008a08908408d08608508709209008208e08c08b,
    0x18a08a18708718908918608618808800000008300008300028f08f08200018300038f18f18200007306d01a00800018708718508518c08c18a08a18208208300000018808800000019109118b08b18708718808818608618408408300000018908900000018a08a00000018708708500000018908908808a08508700000019009018408418b08b18d08d00000018d08d00000019009000028c08c09128708700038c18c19138718700007f06100018c08c18908918708718d08d18808800007f07c06c05f05805604c04a04904003f03c01f00009208708509309108608908b08208c08e,
    0x18308300000019309300000018b08b00000018a08a00000019209218508518308300000018f08f18a08a18708700000018808800000018808808309300005004804603f02c01f00f00700009208d08a09008909308208b08e088084,
    0x18c08c00000018d08d00000018c08c18308300000019109119009018208218e08e18808808300000018708700000018a08a00007c05f05c04c03f01f00009008608508d08a08208b09308408908e088,
    0x18608609108518e08e18b08b00000018308300000018a08a00000018808800000019309308300007105002c01f00f00009208708e08209008c08a09308d08b089084,
    0x19009000000019109118508518408418308300000019009018c08c08300000008509208700000018a08a08800007a05c04c03901900009008b09208e08c087084083088093082086089,
    0x18308300000018508518308300000018a08a00000018808800000018808808300000018f08f08300000018808818f08f08300000018d08d00000018f08f08318808800007006805c04f04c04804701f00f00009208508a08708908f09008d08c08e08b084,
    0x18308300000018208200008408200018418200006d00800018c08c18808818508518208208300000018808800000018808818a08a08508318408400000008a08800000018f08f00000018d08d00000019009018c08c08300000019309318d08d18708718808800007c07a06c04c04a04903002f02c00f00009008d08a08c08708608b09308808408e089,
    0x18608608d18808808319109100000018608608d18808808319109100001700f00008609208f08709108a08208e,
    0x18708700000018708700003502d00009208908809108708208c08a,
    0x18808818608600000018808818608600005704f00008909209108a08508708208e,
    0x19208700009218700007f05100018a08a18808818708708d18608600000018c08c18208218808818608618708718508519109100019208700009218700007f06100018a08a18808818708708d18608600000018c08c18208218808818608618708718508519109100002f02701f01700009208708608a09109308808208e,
    0x18408400000018b08b00000019109118508518308318408408f00000018308300028908908200038918918200006d00800018e08e19109119009018808818308300000018708700000019309308308d18608600007e07d07607006c03d00f00009008b08908d08809208708608c08a08e082,
    0x19009008300000019009018408418c08c08318208200000018608608d00000019109100000018a08a00000018508500000019109100000019109108d18608600000018e08e08200000018708718608618508518808808309300004c04403f03803703603002f02200700009108d08408308208909208a08b08609008508e088087,
    0x19009018208209200000018908918208209208c08608700000019109100000018708708509209008200000018808800003203103002200f00009208b08608f08d08908208808a08e,
    0x18e08e00000019009000000019109118908918708718208200000018808808a08908700000018e08e09008200000018608608d00000018308319209218b08b08900000018a08a18708718608600007106c03203102201f01d01700008d08c08308709109208808608a08b08e085,
    0x08428908908200018438918918200004d00800018508518f08f19009018408418208218808808300000018e08e09008200008428908908200018438918918200002d00800018508518f08f19009018408418208218808808300000018e08e09008200004c04202c02200008209109208a08608808e087085,
    0x18608600000018708700000018808818508508318208200000018808819309308308508200005f05704404200008f08908609208a08709108508b08208e,
    0x18908900000018908918308308418608609208800000018908900000018908918308308418608609208800002d02901d01900009208808708908208c08a,
    0x18d08d00000019109118d08d00000018908900000018308318d08d00000018608608d00000018e08e09219009008508200007f03f03d03002f02200009208d08b08408208e08908808608c08a087,
    0x18b08b00000018408400000018708708500000018608609209108508700000019309318c08c08509209008200000018908900007e07a03203102201d00009008c08408309208708908808a,
    0x18308300000018e08e18208200000018a08a09118208208e08700000019209218e08e09008200000018608608d00000019209218808808d08318608608b08900006003203102200f00d00008b08708408e08808d09208208a08c086,
    0x18308318408400000019209218e08e18c08c09008200000018308318408400000019209218e08e18c08c09008200005e04203e02200008209208908808708c08a,
    0x18a08a18608618808818508518408400000018508500000018608600000018a08a00000018a08a18808819209219009008508200006005e04f04404200009308d09108508b09208e08208908708c08a,
    0x19109118d08d18808818608618208218508500000018608600000018508500000018708700000018908918608608d00000019309309100028508508708200028508518718200005104200018f08f18708718e08e08508209200006005f05e04701f01601200009008b09108d08409208908608508808e08a08c087,
    0x19109118b08b18808818608618208218508500000018508500000019309318c08c18808818708718608618208200000018708708508200000018a08a19109108608508700000018808800000018708708508209009200006005e05405205104f01200009108f09208508d08b08808708908a08e,
    0x18308300000018308318f08f00000018208200000018708700000018a08a00000018508518708708200000008a08808908700000018708718508519209209008200007c07707405705405205101200008909308b08a08e08d08708408508609208c,
    0x19309319109108f00028708718918818a00028708708908808a00006204100018708708f18508519209209008200000019309319109108f00028708718918818a00028708708908808a00005204100018708708f18508519209209008200002602201601200008209108c08509208808908a087,
    0x19309319109100000019009018408418508519209200000019109100000018708718a08a00000018508519309318a08a00000019009018808818a08a18708708508200000019309319109100000019009018408418508519209200000019109100000018708718a08a00000018508519309318a08a00000019009018808818a08a18708708508200005004e04804704404203002e02802702402200008908608f08508708208d09208b08e,
    0x18d08d18308308f00000019009018208200000018808800000018808800000018608600000018a08a18908908d00006706402702401f00f00008208d08b08509308908408608a08e088,
    0x19109100000018a08a08800007e02900008d08b08208308708e09208c08408808a089086,
    0x18208200000018208200000018308318f08f00000018308318208200000019109100000018808800000018808800000018a08a18808808200000008a08800000018c08c18608608309308d00007e07c07707406005705405205100700008309308908808708508b08d08c08a08409208e,
    0x18a08a00000018508500038518500028508500004d02800018c08c18608618208218508518a08a00000018e08e18908918708718208218508509200038518500028508500004d02c00018c08c18608618208218508518a08a00000018e08e18908918708718208218508509200007006e06c06a06806600008c08708d09109308908208b,
    0x08808d09108209308908408b,
    0x28608600038618600004503400018508518c08c18a08a18608618308300000018f08f18c08c19009018e08e18908918508509200028608600038618600004502c00018508518c08c18a08a18608618308300000018f08f18c08c19009018e08e18908918508509200000018a08a00000018508500000019209218308300000019209218308300000018708700000018708700007807607006e06806605805003502d00008d08608709108b08c09308e082,
    0x18a08a00028208200028208200038218200038218200006505502201200018a08a18908918708718508509200028208200038218200004502400018608618a08a19209218308318208218508500000018508500028208200038218200004501400018608618a08a19209218308318208218508500000018508500007807606806605805600008708909309008e08208b,
    0x18e08e18508518408409200008600018600006501400018708718208218608618a08a18508500000018508500000019209200000019109100000018508518408418208209219109100000018b08b00000018a08a00038518500028508500006503200018a08a18908918708718208209218508500000018708700007d07807607006c06a06905805603d00009208408e08c09008708908b093082,
    0x18a08a00000018508500008600018600006503400018e08e18c08c18608618308318a08a00000019109118408419009018e08e18708718508500000019109118508518308300000019309300008600018600006505400018e08e18c08c18608618308318a08a00000019109118408419009018e08e18708718508500000019109118508518308300000019309300007807605805604804403803602802400008f08c08308208909008708b,
    0x18600008600005402500018a08a18708718608618208218508500000018508500000018c08c00000018c08c18508518308300000019309318e08e18b08b19109109008500000019309300000018a08a00038218200028208200006205500018e08e18308318a08a18908909218508500000018308300007807605804804604403803603000009108a08708408309008d08908808209308e08b,
    0x18a08a00000018408418908918e08e18708718508518208200000018f08f00000019309308f00028208208600038218218600002501400018308319209218a08a18208218c08c18508500000018508500007807607404403803600009008a08209108d08708608c08308509308b,
    0x08600018600006501400018208218508518c08c18a08a18308300000019209218908918e08e18508518208200000018308300000019009008300000018b08b00000019309308f00000018a08a00000018508500007807607004c04a04403803600009209108d08308209008e08808908509308b087,
    0x18a08a00000018508500000019309300008600018600006505400018d08d18c08c18508518308318a08a00000018e08e18d08d18c08c18a08a18208218508509200007807604403803600008c08608309308908708508209008e08b,
    0x18a08a18908918208219209218508518808818308300000018a08a18908918208219209218508518808818308300003803000008908708409308808e08208b,
    0x19109118608618508518b08b18908918708700000019109118508500000019009008500000018f08f18a08a18b08b18308318508518208209100000018e08e00000018a08a00007905805605403d03000009208c08708309008808e08d08408209308b089,
    0x18308300000019309300000018308300000019309300002802401801400008308208708908809308408b,
    0x18308300000019309300000018308300000019309300004804402802400008d08308208e08b088093089084,
    0x19209218e08e18808818308319109100000018a08a18f08f09100000019309308f00000018d08d08a18908900005805404401d00008708508908209108d08308c09308408b,
    0x18c08c00000018b08b00000018308300000019109118208200028208200038218200005500c00018208218508518c08c18a08a18308300000018408408f08300007006906806406004400009208a08208e08508308b087084089093088,
    0x18a08a00000019209218508500000018808808300000018a08a19209219109100006005e04401800008908708309108508408d08c08209308e08b,
    0x19109100000018508500000019109100000018508500002c02a02802600008b09108c08908809308508e087,
    0x19109100000018508500000019109100000018508500003403202c02a00009109008908808709308b08e085,
    0x19309318508518208218f08f18308300000018308300000018408418308308f00000019109100000018508509200000018e08e18b08b18608618808800000018a08a00000009218908918508518208200007805805403803603502c02a00009209109008b08208e08908808c085093087,
    0x18308300000019109118208200000018308300000019109118208200000019309300000019309309108500000019309300000019309309108500006806405805402402201401200008e08b08908508c093088087,
    0x18308300000019109118208200000019109100000018508500000018708700000019309300000019309309108500000018d08d18608619109100006806403c03a03902402201800009008d08308b08a08e085089093088087,
    0x18f08f00028208200038218200006501400018608619109118f08f18308318208200000018708700000018a08a00000019109118908918208200000018508509108200007c07806903c03a03200008e08d08908309108608b08c088087093085,
    0x18f08f18408418308318208219309319109100000018f08f18408418308318208219309319109100005803800008e08c08b093088089085087,
    0x18c08c08f00000019009000000019309308f00000019109100000019109118608618208218508509200000019309309100002a02802401c01a01200009109008608a08808908208508c09308b08e087,
    0x18e08e18508518c08c18708718208208f00000019009000000019309309100003a03801200008c08d08808608a08209108e08b093085,
    0x19009000000018f08f00000018f08f18208200000018c08c00000018308300000019209218a08a18908919309318808809100007407006c05805402c00008a08608409008908308708508e08b093088,
    0x18708700000018208200000019009019109108f00000019309309100007d07c03401400009208708608308a08209108808509308e08b] = some [] := by
  decide +kernel

-- p = 59, a1 in [1, 2], 176 certified tuples
theorem c16 : mainCheck 59 1 2
    [0x08408c08b08909508f,
    0x18e08e18908908600000018e08e18908908600005305200009a09608908309009308b,
    0x08308a09308d096089,
    0x08408c08908a096095,
    0x08309109008f095093,
    0x08309009608f08b08d,
    0x08308d08b08e08c089,
    0x08308e08d09209008c,
    0x08208c09008a08d08b,
    0x08209409709208e08a,
    0x08209009308f08e089,
    0x08209208f08b08e089,
    0x38b18b28708700028b08b38718700006703400018908918808818308318d08d18608600005600008f08909209908508b09509109c084,
    0x08d08a08909709b091084,
    0x38b18b28d08d08900028b08b38d18d18900002701400018308318d08d08218608618c08c18508500003600008709808408f09c09508c09408b085,
    0x08709c09008408c08b095,
    0x19a09a00000019d09d18408419709719c09c18f08f18508509e00003602c00008c09c09508308f08908b094099085,
    0x08709c08f08408c08b095,
    0x09d08908f08408c08b095,
    0x08809c09008408c08b095,
    0x19b09b00006c00009a08508408309c09908f09408b088,
    0x09e00007f00009408209b09909109708b086,
    0x18408400004c00008908409108508309c08f09908709508b,
    0x19809800002c00008408208d09109c09608b09508a087,
    0x18408400002c00008609c09008508a08b095,
    0x18808800000018d08d08200002c01e00009208508209c08f09608b09508a099087,
    0x18408400002c00008709c08f08508a08b095,
    0x18408400002c00008709d08f08508b08a095,
    0x19809800002c00009c08e08c08608a08b095,
    0x08c08209d08409109b08f08b096089087,
    0x09109e09c08409408f098095089085,
    0x09508c08b09d09108408208f085094089098087,
    0x09d09c08b08309509409109808a085,
    0x09108c08308609d09508e08408908508a09809408f,
    0x09d08c09408b09908909508f084,
    0x08608e09109009c08f084,
    0x08e08509c08a09509008409809408b,
    0x08f09c08c085089095,
    0x08b09e098085089095,
    0x08908508309c09009508c087,
    0x08a08f09c08808508c089095,
    0x09109008309e08408f085098094089,
    0x09d08509408b09808a09508f084,
    0x08c09e09008409808508a089095,
    0x08200004000009608308c08809c09009508b,
    0x18808800000019609609108a00007c06100008f08c08708e09d08a089085095,
    0x08c08b08508908a095,
    0x08b09809a08a08909408e084,
    0x18e08e00000c00009a08e08708b08a097096089,
    0x09108609208c08b08409709c090098085,
    0x19809818808818708719409400000018c08c09400006e06d00008f09e08309309b098096097089085,
    0x08608e08f08409e09808a085095,
    0x18808800005c00008908708608508c09d08a09609508f,
    0x18e08e09000003300008e09b08809909409809608a086,
    0x09a08a08508409808708b099088095,
    0x08609c09108408b088099087095,
    0x09808509908b08e084089094,
    0x09909309109009c088087,
    0x08b09a09909808908a087086095,
    0x08f08908809b09908708b09609708a,
    0x18b08b09300000018b08b18d08d09300006f06700009208709c09009408c088098086,
    0x09b09508209c09009408c088098086,
    0x18d08d00000018b08b09300000019b09b00007703702c00009909808c09e09608b08709b08f09708a086,
    0x19b09b00000019209200002401400009108e08c08509009909708709209b086,
    0x38a18a08e28608600028a08a18e38618600005602e00019009018808818508519909918a08a00007900009109a08c08909d095094087086,
    0x09d08908f09908609b08d08408b,
    0x09809708809d09009a09308308b,
    0x09709609109d09908608b,
    0x09809709009d08d08309a08508b,
    0x19309300005700009908f09809c08d09a08608b,
    0x09608809b09108309908508b,
    0x08c08908209c09d08f09908308509a09509308b088,
    0x09808408308909d09109708b086,
    0x08b08208309509909809e08608709409008c,
    0x18208218d08d18608600005600009909209108509c08f083095,
    0x09808d083095097096089,
    0x08e09b09d09708908f08408b,
    0x08d08508909d09108308b,
    0x08609d08d084097096095,
    0x09c09b09a085097096095,
    0x08609d08d084097095096,
    0x09808e08308a097096089,
    0x09808d08308a097096089,
    0x09808d083095097096089,
    0x08e09b09d09708908f08408b,
    0x08809908700000600008908309c09608709408a08c08b,
    0x08c08508908a096095,
    0x09408708c08b08908a,
    0x09408708c08908b08a,
    0x09408608c08908b08a,
    0x09408608c08908b08a,
    0x09908b08909408c09008408a,
    0x09408708c08b08a089,
    0x08e08608408209c09008a089096,
    0x18908908f00003900008909409608e08308b09009c085,
    0x08309808909408c08b08508a,
    0x09808b08909408c09008408a,
    0x09808b08509508a089,
    0x19209200006c00008e08408309d09108609908808b,
    0x19209200000c00008309c092085098088099087095,
    0x08409c09308c085099096094088089,
    0x09709a099087098090084095,
    0x08908309108508808d09d08608b,
    0x18a08a09009309208d00001300009a08209709d09108b08a086,
    0x09b09909108708408209d08309a08508a08d08b097,
    0x09d09b09909a09708608b,
    0x19c09c00007800008d08408309d09108b086097,
    0x09b08b08808609d08409708d08a096,
    0x08d09c08808c09808a086096,
    0x09b09809709609908b09508a086,
    0x09b09908a08608409c08d09808c088096,
    0x09908b09c08d08208c09808608a096,
    0x09b09809709609908b08a086,
    0x18d08d09b00006300009908609809708d084094096,
    0x18808800002a00009808708608908809609709909408e084,
    0x08f08808c09b08708a096097,
    0x09a08509609809708e084095,
    0x38a18a08e28608600028a08a18e38618600005202a00018508519909908318a08a19609618908900007900009109a08e08709d086095094089,
    0x09209608c09d09508a08308f09908b087,
    0x09909809408709508e08b08608c089,
    0x09808508909408b08c,
    0x09908708308909408c08b,
    0x09509409808309308508a08b08c,
    0x08b08e09d089087094,
    0x09909808709408a08c,
    0x09509108309808709608a08b08c,
    0x09c09508809808709408b08c,
    0x19309318408408300000018808808509908700000c00a00009c08709509408a08c,
    0x09808a08b09509609208408c,
    0x18208200005800009609508f09909408708a08b08c,
    0x19209200004f00009a08809e09008709608a08c08b,
    0x08909908b08c09c087094,
    0x38318300028308300007804200019c09c19009018a08a18908908e08d00003700009409e08f08508909809508808c,
    0x19009018f08f09e00001f00008c09d08909909608a08d08208b,
    0x08c09b08e08209708b08a,
    0x09a09909708608b08a,
    0x08b08609a08e08209409708a,
    0x08809108b09b09e096092083,
    0x08209508c09609708a,
    0x18a08a00000018708718408419009019d09d18908918608608200007904c00009709608708c08509409309d089086,
    0x09808708208b08909408c,
    0x09e09709509808e09d085089,
    0x08b08a09309d094089085,
    0x08909d08d08409708b08a,
    0x08f09e08e08209409708a,
    0x09409708b08a09309b092083,
    0x09609708809509408908a,
    0x09c08c08b08a094087089,
    0x09108409d087097095094,
    0x08b09508e08409a09408808a,
    0x08e08709609509908209708a,
    0x08c08709b08e08209708a,
    0x09c09408709608908609708b08a,
    0x19109119309308d00003300009c09809409308208809e09508f08b09908c085,
    0x08608809c09409608e08c09a082,
    0x09809008308e08409509a09408c096,
    0x08b09a08709409508609608c,
    0x08909808809408c08a09e082,
    0x09d00007000008208309408e09009e08c088,
    0x08d08308409e08e08a08c088,
    0x09a09408e08208709109009e08a086,
    0x08b09a086087097095094,
    0x09909808e08508209708909508c08b096094,
    0x19409418b08b18a08a18908909d09000005d00008a08508d08908b08709e08f082,
    0x08508909809109608f08209e086,
    0x18a08a00003d00009908709508a09309708c08509e082,
    0x08a09609508c087097,
    0x28908918838318300038918908828308300005001b00018b08b18508518308319809819009000005600009908d08609708f08e08a09e082,
    0x08f09e08e08209709408a,
    0x18908909000002d00008e08d08909508a08509408709209e086,
    0x09609808508c09708a,
    0x08909a086087097095094,
    0x19409400007d00008a08709709209109608e08d09b083,
    0x09808809409508a08909e083,
    0x09608e08a09509008508909408709209e086,
    0x08d09e086087097095094] = some [] := by
  decide +kernel

-- p = 59, a1 in [3, 3], 312 certified tuples
theorem c17 : mainCheck 59 3 1
    [0x09309b09c09808f084,
    0x08f09b08c08b095084,
    0x08c08b08909508f084,
    0x18508500000019809808700000018c08c00007605601f00009108d08b08809809308908c08f08409c083,
    0x19b09b18808818408409e08600006a00009308408509209809509008b083,
    0x09609008b09508e09c09b084,
    0x19209208600002a00008708509509c08409609b08f08b083,
    0x09d09809308e09b09c084,
    0x09608f08b09508e09b09c084,
    0x18508508700000019809818508508700007603600008908209108808f09709308d09b084,
    0x08908c08b09508f084,
    0x18408408800002a00009108709908a08408f08b095,
    0x09508b00000018608600006105c00009b08709809508608308c09609308908f,
    0x09c08709309808c089084095090,
    0x09509909208708408309c08c09708a08f,
    0x18408408509c09408b00006100009308409b09908709209508c083090,
    0x09c08d08c08808409309908908308f,
    0x09c08d08c08708608308a085093089084099095090,
    0x08b09509809408508908308f,
    0x09809108308a09c09508f09308b09b085,
    0x08c08508a08b095090,
    0x08c09508308a09908f09c092085,
    0x08c08508a08b095090,
    0x09108709d08509b08408c08b095,
    0x08608408c08a08b095090,
    0x18608600007c00009c09509608e09b09408b084,
    0x18d08d00007c00009508c08a08508308408b09609b08708f,
    0x08b09308509808908409508f,
    0x08309c08b00006100009608a09b08709c08c08409508f,
    0x08b08909509c090084,
    0x19a09a00003c00008c08908308b085094092099090084,
    0x08b096092099090084,
    0x08f09b08b094099084,
    0x18608600007c00008a08508309909408b084090,
    0x09908b08a09508f084,
    0x09308909d09808f08c09509c084,
    0x08b08909409808f084,
    0x08508a08b09509c090084,
    0x09108908f08c09c095084,
    0x09008b09c08c095084,
    0x09a09208c08508408309508b09708a09c08708f,
    0x08b08308508a09409908408f,
    0x18d08d00001c00009408908a08309209908509c08408f,
    0x09d08509b08908f08409309908b083,
    0x09c09808508909508f,
    0x18408409c08b00006100009108508409808b09409908908f083,
    0x08c08509308e08a08409609b08f08b083,
    0x08508409509909308b08a08308f,
    0x18508508609a09809900000a00008a08309008409c09509308b,
    0x09d08a09b08f08b099095084,
    0x19709719109108900000018308309c09308b00007106100008a08908f09d08c095084,
    0x08b09808909508f084,
    0x08a09d08b093099084,
    0x09c08908a09809508f084,
    0x08c08909d09c095084,
    0x09508c09609b08508908309c08408f,
    0x09108509c08908f09908408b095,
    0x18608600007a00009008708508c08b09c08408f095,
    0x08a09009c091089084095,
    0x08608209b08d097090092099084,
    0x08c08908b08a09708f,
    0x09209c08909108b099095084,
    0x09508909409a09b09109c084,
    0x19209200005900009208b08a09509009c085084,
    0x09309008a09a08f09b09509c085084,
    0x08d08a091089090095084,
    0x08a08909109c084085095,
    0x18c08c00000018c08c00001b00f00009a09609108d08609c08909308f08c083,
    0x09609a08808d09509309009208b083,
    0x08b08d09709b08e092084,
    0x09908809208e08409608709b09308f08b083,
    0x09b09408b09109c08f09808808e083,
    0x09b09c09808709408f08c084,
    0x08b08d09608e092084,
    0x08e08c08208a09709109b09308d086,
    0x18e08e00000e00009a08a08508408f08709509908b083,
    0x08e08309509909308b086092,
    0x08909108e08b08f088099084092095,
    0x09408908209c08808f08c09509308b085,
    0x19809800001e00008d08908408c09509308b09a085,
    0x18908909600007700009708209308d09008809c09408b092085,
    0x18908918a08a09600003700009709408809309508f08c09a08b083,
    0x08809509308f08c09a08b083,
    0x09008808e08409208c09509308b,
    0x09b08809509808c08b09408708f,
    0x08708c08b08909408f,
    0x18208209e00001e00009008d08a08709a08509c08409508c09308b,
    0x09408c08808b09709a08708f,
    0x19309319509508b00006100008e08d08608c08509108b08908f094,
    0x09709309608808e08c09a08f08b083,
    0x09509408809308c09a08b08308f,
    0x08e08809008609209508c09409308b,
    0x09208b09c09908508c08f089084094,
    0x18708718408418308318208219609600005800008d08b09008809409c085092,
    0x09409c098092088090,
    0x18e08e00000e00008e09b08709308b09508f099084,
    0x09008609908408309608e08b093092,
    0x08909d08b099094084,
    0x08b099084087094092090,
    0x09609809008808409c08608e092,
    0x08d09408e08808c096090084092,
    0x09908509809308c09708709208f,
    0x09308608408509809709908709208f,
    0x09308e08508c08b09708f092,
    0x09008b08808408709908608e09708f092,
    0x08c09808509208808f099084094,
    0x08508b09508d09908c083092,
    0x18e08e00002e00008e09a08808f08b095084099083,
    0x09608509308409009908b083092,
    0x09508f08b088087084099090093092,
    0x08c09809408309a09308b08708f,
    0x19a09a09e00000e00009a08809608409008309c08609209308b,
    0x09d08d09a099095084,
    0x08909009308808f08c09c094084,
    0x19309308c00004b00009609308a08709a08f08909209508e085,
    0x08908408809908b08a091086095,
    0x19009008c08f08909408400001900009609009c091088099085,
    0x09608a09908909509c087092091086,
    0x09809108409908f08a08d08708e086095,
    0x19209200005900009209a08e08f09409b089093091085,
    0x08b08709c09908608c08e09508908f093084,
    0x19709700003f00009509808e09b08609a09408d084,
    0x18608600006200008f08e08508c08b09a08608d094,
    0x18708700000018808800000018308300006e06605400009608a08709b08608b09409208f09a085,
    0x08a08d08508c09708f,
    0x09409308b09a08708c095091092084,
    0x18b08b18308319909908a00007900009c09a08c08909d086085094,
    0x09a09308a09b085090089092091095084,
    0x09108909308b09508f099084,
    0x08b099084087094090092,
    0x08609008b08d094092,
    0x08a088086089094092090,
    0x08809309b08c09708709208f,
    0x08c08608509809a08808f099093084,
    0x08909108d099095084,
    0x09b09208608c09c08a09a08e09409908808f084,
    0x09c08708608e08d08c094,
    0x18708700000018808800000018308300007603602c00009508408c09a09208a09308e099085,
    0x19009000000008a09700005e00700009409309008b08708209b086099085092,
    0x09508c09a09208a08509408f,
    0x09308809a099091092084,
    0x09409b098099092088091090084,
    0x19b09b19709708b00007900009208c08a09a08909e095084,
    0x18708700005600009108509908f08709509209c086,
    0x09d09c089093098084,
    0x08409e09308809809408f08e089083,
    0x08a093091092098084,
    0x19a09a18708708500001a00009b09508a08708d08309708b09008e09609c084,
    0x09318300019308300007c04300018a08a18f08f18608618408409908500003a00009609209b08808e08a08f08308d097091,
    0x19609618908908d08c00000700009108b09909c09308708c084095090,
    0x09d08409b09608709109508c083090,
    0x08c08508a08b095090,
    0x08c08508a08b095090,
    0x08c08b09509c084090,
    0x08b096092099084090,
    0x09d09b08809c08e08a09508f084,
    0x08208a08b09509009c08e087,
    0x09d08708608c08f09c08e084089095,
    0x08d08c08a08708b09009c08408f095,
    0x09d08808709608e09c09108b083,
    0x18208209c09209608b00006100009608f08609c08709109009508e08a083,
    0x08c08508408a09609109508f08b083,
    0x09d08d08708e08408f09108a08b095,
    0x09d08c08f08708d08b091095,
    0x09708709108c09c08908309008f,
    0x09608709108d09c08908309008f,
    0x09e08509a09408e08908308f,
    0x09809008b09108509408e08908308f,
    0x09c08c082092091085093098084090,
    0x09d09708f08709b08d09808a083090,
    0x09409b08e09109c084090,
    0x19409408d00004f00009609209108e08909c084090,
    0x09608e09c09108f084090,
    0x08f08908209408708e09b084090,
    0x09d08d09609b084090,
    0x09e09808208a09309008708e09108f,
    0x09308509c08e09108409008f,
    0x09e09408409809008509108f,
    0x09808b08208a09309008708e09108f,
    0x08308909309808509109008f,
    0x09e08208909409809008509108f,
    0x09e08e08d08a09508f084,
    0x18208200000018408409808800006000600008208b08508309308a09908808f,
    0x19609608d08c00000700008a08709609d09009509108608408f08e,
    0x08a09d09c095085090,
    0x09a08509108c08209209c09008e087,
    0x18808819e09e08c00005700009a09608b09c09b08209209708d087,
    0x18a08a00004b00009609308a08708e08f09c091090084,
    0x09508b09c09b08608c09609008e09108f084,
    0x18708708209e08d08c00000700009e09209909508708d09709c08f085,
    0x09208509108b08209509009c08e087,
    0x08e08708f09b09609509d091090084,
    0x08f08d09d08408909c08708e095,
    0x08809608309109c09908a08f085,
    0x18d08d08c00002700009a08b08308209408a08e09609209109708d087,
    0x09809209109008f08e093089085,
    0x09608509b08f08708e090091,
    0x08909509b09108f084,
    0x19c09c18608618708718308319b09b00000019109109b00006c06a00008608a08708208b08d08809609c09208e,
    0x09c08c08d088089098093084,
    0x09108f08c09509c098084,
    0x09709308e09108f09c08209909608a086,
    0x08608a09609209108e,
    0x08908609708a09609109208e,
    0x09408e09109b09808d096084,
    0x09c08c09008a08809808908e093084,
    0x19509518508518308300002c00009a09609008f08a08909408809208e,
    0x08208e08a08709309708909b088092,
    0x18a08a00001700009408508f08a09309208908308e,
    0x19509509600003300009809709309208508409008d09909508f09108b083,
    0x18908909308a09609500001300009109008a08509409208c08e09a08f08b083,
    0x09409008708508e09c088092,
    0x08e09608408c095092090,
    0x08d09c09608608e092,
    0x18408400003a00008409c08d08709608e092,
    0x18a08a00004f00008a09409808e09109c088084,
    0x09a08708608c08f09c08e084089095,
    0x09d09208409609008509108b099093088,
    0x08b08c08d09508f086099083092,
    0x09208d08409808b08a08e091094090087,
    0x08508409d09508f08e087092099083,
    0x09608f08708509308409009908b083092,
    0x19009008400001a00008808408d09908e087096092,
    0x09209d08f08b099084088095,
    0x09409108b08508309008e08909308f,
    0x09808d09708c09108608909408f,
    0x09409108509009908e08908308f,
    0x19509509300000018908900006b05700009008e08c09409809609108f08b087084,
    0x18908900005700009109408e08a09908808f,
    0x08d08508f09508e089093084,
    0x08b08a09909408808f,
    0x09208809909009108f08e083,
    0x08b08508f08e089094,
    0x08f09708409808c083092090,
    0x08c08f09608808d093092090,
    0x08d09408e092084090,
    0x09008e08508a09408f,
    0x08a08409408808f098090087,
    0x09709908d09209008c09308f087,
    0x18f08f00007100008d08b08809108f09209008c09609b087,
    0x09609709108b09308f08a08308e,
    0x09909709608509108e09209a09008d08b082,
    0x08c08a08d08609409709208908208e,
    0x19509500003b00009808709608c08e09408b08f086091,
    0x09809409208908409a09108f09508708e,
    0x09709308708609608d09908a08f08208e,
    0x08a09708d09408f08608e,
    0x08c095084090092091,
    0x19309308900001700009d08f08b09309c08e091090088085,
    0x09808e08408908808d09309109009508a,
    0x09908a085093092091090,
    0x08709a09008609409209108f08e,
    0x08d08a09409209008e,
    0x18a08a00004700008a09308f09209109c08e088084,
    0x08808409a09208d09808709508e,
    0x18b08b09300006f00008f08c09609409008a08608e,
    0x09e09608608409109c08808e,
    0x09208d09408709809108608e,
    0x08908808709208409a09809608608e,
    0x09208808608c08508909c08e087095,
    0x09108b09a08708d08408f09508e,
    0x09709309208c09408808709609509d091090084,
    0x09b08808609208409009c08e087095,
    0x08c09709609209308f08a08308e,
    0x09d09609109c099088085,
    0x09b09809709608609908e08a082092,
    0x18f08f08c00005700009909609108808f08d08a09809009408e092087,
    0x19d09d00004000009d09c09609008708f09309108b08e,
    0x09d09c09608809509008709409108d08f08508e,
    0x09309809109c09a08f08708608e,
    0x09b086085093092090091,
    0x09108d09409808708608e,
    0x099086085094092090091,
    0x09109208a09e08708d08e095,
    0x08a08909609209008e,
    0x08708f08b08909408e,
    0x09009808509108f08e,
    0x09009808509108f08e,
    0x19c09c18308319209219109118f08f18e08e08a00000019709700007903700009609808f09109008e09408d087084,
    0x09808e08909709108608f,
    0x08b08808f08909408e,
    0x08c09408e09008f09809a087084,
    0x08e08d09409009808f086091,
    0x09008e08b08708609809609708c092084091,
    0x08709809408608c08909509209008f091,
    0x09b09809709309008709c08d08a09908608e08208f,
    0x09409008508b09309108608f08e,
    0x18508509b09800002200008f09709509308c08509009a08809808a092082,
    0x09409608908b08608409b09809108f08e082,
    0x08f08a08908b09d09409608e090084,
    0x08909409208409008e,
    0x08708909409209008e,
    0x08708909409209008e,
    0x08708408b08f08909408e,
    0x19e09e18b08b09500001f00009c09a08709108f08908209209008e,
    0x09008c09808909108a087094,
    0x08c08708908a09408e,
    0x09a08509408909b09308e08a08208f,
    0x18208208309e08d09700000700008509408909b09308e08a08208f,
    0x09e08d09008e08f08c09808a087094,
    0x08e08d087096092090091,
    0x08d08b00000018c08c00004303f00009909609b09508f08909809a09008e084,
    0x19309300007f00009608809208b09a09408f08d082,
    0x08909408b00004300009a09808f09908b09008d096084,
    0x18c08c00007f00009608c08b08909808d08f09a09408e084,
    0x39219219b28a08a00029209209b38a18a00007d04100018908918c08c08519309319109119009000003d00008a09b08b08d09609408f091092090084,
    0x08f08a09609d09409209008e084,
    0x19909918808808600001200008c08908e09708609309b08a08208f,
    0x08f09c08c09009e089095093084,
    0x09709308609b08b09908a08208f,
    0x19a09a00000018308319a09a08c00000018908900005805702f00009209108d09308e09408a08f088,
    0x09808f08b09909008c083092] = some [] := by
  decide +kernel

-- p = 59, a1 in [4, 4], 283 certified tuples
theorem c18 : mainCheck 59 4 1
    [0x08e09c09a09308b083,
    0x09609b09309809d08b083,
    0x09c18800019c08800004e03900019b09b18c08c18308318808808600007600008409b08d09308309008b,
    0x19b09b18308318808818608600007600008d08708f08508909c08309008b,
    0x08d08f09c09b095083,
    0x09308d09b090095083,
    0x19208800009218800007904e00019b09b18d08d18c08c18408409e08600003600009309209808708f08908d09c090083095,
    0x09309808908f095083,
    0x08308b08908f08409509308d,
    0x09108309209308d08b,
    0x08f09209b08d08b084,
    0x08f09208d08b09b084,
    0x09908309709608f08b,
    0x09309809108908f08b084,
    0x09c08f09608b09108d084,
    0x09308d09709d095084,
    0x09508309608f09308d08b09c084,
    0x09608608d08908f08b,
    0x08d096095099092091083,
    0x08c08a08b095090083,
    0x08d08909108b09308c095084,
    0x09309809508908f083,
    0x09608b08209908d093095084090089,
    0x09309109008908c09208b083095,
    0x08b09309009108c08f097084095,
    0x09308908f092099095083,
    0x19a09a18908918208218708700000018e08e09d08208700000c00400009d08709c08609208d08b,
    0x09208609c09509408708f08d,
    0x08909108b08f08a095084,
    0x28208200038218200002d01800019109118308318508518408408700003c00009b09108f09608309308d,
    0x08b09508a08308908f,
    0x09308c08d08a089091084095,
    0x08b08409508908a08f,
    0x08b09908a09e08509508f09c08c089083,
    0x08a09308d083096090,
    0x096097084095089090,
    0x19b09b18508518408408700001c00008808408f08b08a09e09b09308308d,
    0x08b09508a08908f083,
    0x08909e092099095083,
    0x19d09d19809808200002800009708c093091084092099083095,
    0x08409608a091095090089,
    0x19a09a18908908700005400009d09609208309308d08b,
    0x09d09308f08e09508b08c09409908a090084,
    0x09e09709309508f09408508d,
    0x09409008b08c09e08a092099085083,
    0x08f08e09408d09508b08c09e08a084,
    0x09509408508c09708a08f,
    0x08b08e09c09b093083,
    0x08909c09009308b083,
    0x08909c08d09209d08b083,
    0x08e08b08d09c092083,
    0x09409a09608a09d093083,
    0x08d09709d09a08b083,
    0x09609a09009308b083,
    0x19709718408408600006a00008908509d09609009b08308b093,
    0x18808818308319c09c08600006a00009608409b08309008d09208b,
    0x09609108808509d08409b08309308b,
    0x09609209308d08809008509a09408c083,
    0x09c08d08809009a08309308b,
    0x09609a083088090095093,
    0x09a09108509408808f09c08d09208b083,
    0x09609b09009308b083,
    0x09609809509009d08d09b09208c083,
    0x09709009509309b09808b09d083,
    0x09008e09c09a09308b083,
    0x09609009209508d09a08b083,
    0x09d09709009a095093083,
    0x09a09609b09009308b083,
    0x09e19709718408408600002a00009b09609009a08409509208509809d08b083,
    0x08909c088090095093,
    0x09609108808d08608409d09a09308308b,
    0x09609a088083090095093,
    0x09c09708908f095084093,
    0x09708e09a095084093,
    0x09c09708909508f094093083,
    0x18e08e09608d00006900009b09708e09a08f08c08b093083,
    0x09c08409808908f08c08b093083,
    0x08309309008b08d092,
    0x09409c09308308d092,
    0x08d09a099095093084,
    0x18408408709d09808800000400008d08309909508509c094084092,
    0x08b09709d093092084,
    0x08d09a099095093084,
    0x09709609d08b08609508d,
    0x09609308608e08d08c08509709d08b083,
    0x09d08f09309208d08e097084,
    0x09708409008809a08f08608b09508d,
    0x08e09b08608208b09408f08908408d,
    0x08a08e09b09109608308d,
    0x09709108308b08908f084095093,
    0x09708908609d084095093,
    0x09109b09a08408608d08b,
    0x09a08908609108209709d08f08808b08d,
    0x09009a09b08308509308b,
    0x09a08809b090085095093,
    0x08909d09b08408d08b,
    0x08b09308909109d09708d084,
    0x09909a09708f08608b,
    0x09709308b08708f09408909108d084,
    0x09c08f09608b09108408d,
    0x18208200000018c08c00000019509500005805703d00009d09a08209908a09308e09709408f088,
    0x08908f08b08609b095084093,
    0x09609008e08f09708a09108b084093,
    0x09109c08e08f089095084093,
    0x08e09609408609d09708d084,
    0x09708e09b09308b083,
    0x08f08c099092095085094093,
    0x08f09209b08b08d084,
    0x09909c090094092084,
    0x09108f08308608d09b094084092,
    0x09108d099095093084,
    0x08b097091093092084,
    0x087097094091093092,
    0x08f08d099095093084,
    0x09c08408f09608e08608c08d,
    0x08b08909408e08d08c08609c092084,
    0x18e08e00005400008708309909408609509c09309208d,
    0x09c08a09609208f09308b083,
    0x08709908308b08d08c08f092,
    0x08509409308908f08c,
    0x08409508909009308c,
    0x08908308b09408f08c,
    0x08909509009908c083,
    0x08f08c08b095093083,
    0x08608a08b095090093,
    0x09908d08709509108b09408908308f08c,
    0x08409508909009308c,
    0x08a09309908408809008c,
    0x08d08509c09208808f08c,
    0x08508b08d09209508c,
    0x09209508409409309008c,
    0x08e09c09b09308308b,
    0x09d08e08c09b09308308b,
    0x09d09409308c08308b,
    0x08d08908808f08c08b,
    0x08a09c09009308308b,
    0x09008f08c09a09308308b,
    0x08a09009308c08308b,
    0x08d08908808f08c08b,
    0x09509109808e08b09a094083,
    0x08e09108c09709308b08908f094,
    0x08c08309308d09208b,
    0x08b09809308508908f08c,
    0x09208309509409308c,
    0x09609208b08d08c09a088090,
    0x09009908409408b08308d08c092,
    0x08d09809209008408c,
    0x08b08d08809a08409008c,
    0x09d08409908308b08d08f08508c092,
    0x09108c09c09408408b,
    0x08d09208408b08c093,
    0x08409509309408908f,
    0x08508e08b097090084094092,
    0x08e08c09c09a084094,
    0x09a09809308908808d08609209c08b08708f,
    0x08d09909208309308b,
    0x09d09b09008209a08c08408a09208d09908b083,
    0x09209908409509308809408a08f,
    0x09d09c08409409309508f08508c092,
    0x08709009309509408c,
    0x09108e08508d09409908f09308c089082,
    0x18308309b00001a00009908308b09e08e09009308c089082,
    0x09408a09009c08d08308b,
    0x18408409a00000018408419c09c19509500006e06d00009409008908c08b08d08e08a,
    0x08c09e09808608709408d08e08a,
    0x08a08908708e09208d08b,
    0x08f08308d09908b08a082092,
    0x08800007000009e09308f08b08508d08e09708c,
    0x09e08308d09908b08a082092,
    0x08909a09609008d083,
    0x09a09508a083096090093,
    0x08b09a08409508d08c,
    0x09309208b08409508509a09408d08c,
    0x08e08409408208c08909d086093,
    0x08c09108909d084095093,
    0x08e08908b09d09109709508d08c086,
    0x18708700006000008409908909709109508d08c086,
    0x18c08c09600007300009008a09108f089084095093,
    0x08408b097091095093,
    0x09008c08309a096082093,
    0x09a09608e08908208409508d099083093,
    0x09108b099084095093,
    0x08b097092091095093,
    0x19e09e00005000009609b08d08808f08c092093095084,
    0x08b08909908f08d08c092095086,
    0x08208b08d08c092095,
    0x08f08d099084095093,
    0x18708700007000009108808309908d095084093,
    0x08d097092091095093,
    0x18908900002700009509208909109408609908c08d083,
    0x09508409308c08708a08908d083090,
    0x08709608d08908a08f,
    0x19909908300000018f08f00007905400009609508908c09308509409709d08d086,
    0x09d09609108c08b09b094085093,
    0x19409408908e00001b00009608f08a09009a08808208d08b,
    0x09509008e09208c09a088082,
    0x09008f08c09a09308308b,
    0x09008f08c08509a08308b08d,
    0x09609009508808209209a085,
    0x09009a09508d09408c085,
    0x08b08508309608408f09b086093,
    0x08b08308609609808508908f,
    0x09708e09108f09508908508c093,
    0x08a08e09b09308308b,
    0x19209200004d00009509208b08e09309b08c08f089085,
    0x09409108a08409d08b08508c093,
    0x19209200006d00009309208b08a08808908e08f08c086,
    0x09409008909a08f08608a08209308b,
    0x18c08c00000019b09b00000018a08a00006b05805700009d09509a09408e09309708b086,
    0x09208e08f08d08b08509a08c097082,
    0x09508d08709108209a09708b08e089086,
    0x09c09008708508f09b09908a09a08308d08c08b082,
    0x09a09409008c08a09308308b,
    0x08f08d08a08208c09a09308308b,
    0x08c08309309208d08b,
    0x09d08d08308f08c08b08a082092,
    0x09208b08a08f08d08c,
    0x08709e09700000700008d08309c09e08b08a082092,
    0x09d08a08309508c09209a094085,
    0x08d08a085093092090,
    0x09d08909109308d08408b,
    0x19c09c09a00007600009909208908c08b084091093,
    0x19809818f08f18a08a19509500003f00008d08409308c08e08b089082094,
    0x08c08b08709d08209308908e094,
    0x09508c08a08608e08409b08208d08b094,
    0x19a09a18608608818208200004800009609b09509208c08308b093,
    0x09508c089091093094,
    0x08b08708908a08e08c,
    0x09308f08d09508408609408c,
    0x08a08309b08809808d08608908f,
    0x09308e08908708408d09508c08f094,
    0x09a09808509408a08f,
    0x08809808e08908f09b093092086,
    0x08c092095094085093,
    0x18408418308319809800000018508509800005004c00008c09c08b09d08d08e084095094089,
    0x18708700005400008d09d089084095093094,
    0x09509208408908d08808209a09408b08f08a,
    0x08709908b097090084094092,
    0x08c08609409e09c08d096082,
    0x09709908c096094093089084090,
    0x09208308a08908e094,
    0x09208f08508909b08d09408e08a083,
    0x08b088099087094093092090,
    0x097089094093092090,
    0x18808800000019209209c09300006000d00009d08808d09b084093091089094,
    0x19309300003900009109509409308808c090084092,
    0x09b09708408908c08d08a08b08608f,
    0x08c09d09708a09208308b08d099082,
    0x18308309800002e00008909a08c08809708a08f,
    0x09d09c08408b09308609508f08c092,
    0x08508409b09608709708a08f,
    0x09108a08209508d08c092093084,
    0x09a09509408409608e08c,
    0x08b08a08708f08d08c,
    0x08308909a08408e08c09408d08b,
    0x09a08408e09608f08608d08c,
    0x08b08909e09a084094,
    0x08e08f08708c08b09a08408d094,
    0x08708f08509509209a09408408c,
    0x09a09408708f08d08c,
    0x09308409e09608f08608d08c,
    0x09709e093095084094,
    0x18e08e00005400008709b08b084093095094,
    0x08b09b08909208d09708a09408709e082,
    0x08b08709708d09908209208609b083,
    0x18b08b00003d00008a08409509309708c09e08509c082,
    0x09309508f09409e09708c085,
    0x38318318b28908900028308308b38918900004e01900018508519809808419009018d08d18308300005600008b08908509709208a09e08309b082,
    0x09509409a08c08b08208a09209e085099083,
    0x08f09709a08708208309c08c08d08b,
    0x19009000007000009708208509509408a09e083,
    0x19809800007000009c09708d08708208a09e093094085092,
    0x09508509708c09208a08f,
    0x09808408309e08a09208c085,
    0x09b08d08908708b08a08f,
    0x18708700005400008d09d089086093095094,
    0x08a09208b09a09e09b083,
    0x09408908209609e08609b083092,
    0x08708208a08509409e083093092,
    0x09808c08a09208509509409308409e083,
    0x18508500000019d09d18508509800000018708700005004c03400008d08a08308809108609e095094089,
    0x09908609509709008908d08c09308509e084,
    0x18708700005400008b09e089086093095094] = some [] := by
  decide +kernel

-- p = 59, a1 in [5, 5], 230 certified tuples
theorem c19 : mainCheck 59 5 1
    [0x08d08a083097096089,
    0x08c08408908a096095,
    0x08a08309308d096089,
    0x09308d09b090095083,
    0x09109d09509c097089084,
    0x09b09d08309009c08408f095,
    0x09408309308d096089,
    0x08f09508409308e089,
    0x19e09e08600005c00009008309208d096091095093098084,
    0x09409709108409d09808b090083,
    0x19e09e08600003c00008908808509c08f083090095,
    0x09709309009509b098083,
    0x09009408d096089084,
    0x09009509308e089084,
    0x19809808600000019809819e09e18508500003c03a00008908409708f08b09609b083,
    0x08608d09d08908409008b,
    0x08d08a08209309809008308f08b09c084,
    0x08f095093098089084,
    0x09409608909c098084,
    0x09009808f085095089,
    0x09309108e08f089090095084,
    0x08909309808f095084,
    0x09008f09e098089083,
    0x09409109008c09708f08a093098083,
    0x08608409409309708d096,
    0x09a09308d08b084096091089,
    0x09b08508409408909108d,
    0x09208e08508b09409c08d096084097,
    0x08a09308309708d091096,
    0x09408408909108d096,
    0x09208e08308b09409c08d096084097,
    0x08c09b09109d084097,
    0x09208909c08d09608708e095,
    0x08d08509d08b084097091,
    0x08e08a083097096089,
    0x08a08309308d096089,
    0x08f09009309208509808a097091089083,
    0x09e08f08308b08e097089,
    0x19e09e19409408600004c00009c09308709809009608908b091084,
    0x08808f09408909108d,
    0x08b08a097083093089091098096084,
    0x09208a082094090098083097091089,
    0x08308b08f09509308d091096089,
    0x19209200003700009509e08f08d089096091084,
    0x092093098084096091089,
    0x19209218a08a18308309908500003600009b09208b09008a09108d089097083,
    0x08508f09408909108d,
    0x08e082090094098084089091,
    0x08f09109009308a098083,
    0x09008a09d08409b091083,
    0x08e08608508209808d09308a096089,
    0x09008b09109c096084,
    0x08a08e097096089084,
    0x09708409608f08b089,
    0x09208d08e08b08909609008a084,
    0x08f09209b08409008b08e089,
    0x08608308a09708d096089,
    0x08608d08b09108f095084097,
    0x09108d08f095097084,
    0x08f08608a09708d091,
    0x08f08609408909108d,
    0x18708718308308500001e00009e09008308608a09708d09c084096,
    0x09609c093098089084,
    0x08909c094098096084,
    0x08f09209109009e098084,
    0x18208200007000009e085091096092098089083,
    0x09609109e09008a098084,
    0x18908909b00007900009c09009d08f09e098084,
    0x18208218708708500000018208218708708500001600e00008309e08609308d096089,
    0x08f08709508e097089,
    0x09108308709608a09208908e097,
    0x08a08309308d091096,
    0x08f08308e09308d095097096089,
    0x08a09608309208e097089,
    0x08908e08a083097096,
    0x09509708309308d091096,
    0x08508308209808f09309509608e097089,
    0x08d09209108308e08f08a08b084097,
    0x09509108a08908308e097096,
    0x09209308708e08d096095097089,
    0x19709719209218708718408418308308500004e00009309b08a08608f08d08b089,
    0x08e08d083095097091096,
    0x09408909108d096084,
    0x08e097084089091096,
    0x18b08b18a08a18708718408418508500003e00009b08b09508f09608309708d089,
    0x08f09808a083097091,
    0x08708300018718300006103e00018a08a19209218408418308308500005e00009708f08809b08a08608d089,
    0x18908900000018908900007103900009209108f08a08309a096095097089084,
    0x08f097090085095089,
    0x08d08908b09d09109209908a084083,
    0x09308f08508209808809208d09b083089,
    0x08d09908b09709608f08e09308a083,
    0x08c09309009609e091097098084,
    0x09309708c08909508b083,
    0x08c08a08b095090083,
    0x08e08c08208d08a09d093095084090,
    0x08408f08d08a08b095,
    0x08a08308b09008408c09509308d096089,
    0x09709008b09308308f08c089095,
    0x09208409509308c090,
    0x09d09708a09008c08408f095,
    0x08b096092099095083,
    0x09408a09308c090083,
    0x08f08d09d09608a08b095083,
    0x09408e08d08309708f089,
    0x09308c09708308f089,
    0x09e08809908609a00001400009808608309408e09308c08f089,
    0x09509308608a09008d08908f,
    0x09309e09809008908b08509408c08a083,
    0x09809609009e09108e08b08908f083,
    0x09408b08808f08e089,
    0x09608209b08d09308308b,
    0x08d09708a09d083090,
    0x08808d09109d08f08408b,
    0x08809b09d09308e089084090,
    0x08509408708208e08309b08b096089,
    0x09108e08c08508908308f09d08408b,
    0x08a08308208f08709d08d08908b,
    0x09809408209308c09708a09008e08708908f,
    0x09b08e08a08908409d09009308c085,
    0x09308908f08408c09d08b091085,
    0x09708509808f08a09308c090083,
    0x08908608d08a096095,
    0x09408608c08908a096,
    0x09408709d08509509308c097,
    0x08309d08d08b095093082090,
    0x09908c08308b09109808a092082095,
    0x08c08f09d08509008a096095,
    0x08509408c08908a096,
    0x08409408c08a096090,
    0x08409c08c08709508b09608a082097,
    0x09409a09708308a096,
    0x08a08409409708d096,
    0x08d08a09d084097095,
    0x08408f08b09109508d,
    0x19c09c00002a00009509709208c08b08a08609608909c082,
    0x09408608c09008a096,
    0x09209a08509408f08e08308908a,
    0x09408909308a09708608d096,
    0x08b09308c084097095,
    0x19c09c00001a00008708508309508c09709208a08f09c082,
    0x18a08a08b00007100009608b08a09309508508708c097,
    0x09108409409508a09008308d096,
    0x19c09c00005a00009708c08309c08b08a096095089082,
    0x09d09609108a08c08908508f095,
    0x08609d08d08409508a09608c097,
    0x08c09b08608209708a096,
    0x08409009108d096095,
    0x09a09308d08b09608908a08408f095,
    0x09408409509609308c097,
    0x08a09708608d096095,
    0x08c08909d091096084097095,
    0x09409308608409509608f08c08a089,
    0x08d082085090091096095,
    0x08309908c09109408209708a,
    0x08f08b09109509608d,
    0x08c09209008d09d08308b,
    0x09409309008c08a096095097085,
    0x09508d08b08709408508c09709008a,
    0x08309309009608d08b,
    0x09209109c08c08a096084090,
    0x18b08b09b09d09908700001200008208909709609109208b08d08a,
    0x08d08b08309208e09609108409008a,
    0x18508500002e00008d08509609109008b08709c082,
    0x09109a09608a08b087082097,
    0x09408509909208c08a084097,
    0x09408209e09608c09c08908b08d087,
    0x08609d08908709608d08b,
    0x08d09d09008309108a,
    0x09109409e08708d08a,
    0x09109d08a08b09208708d,
    0x09008308709109608f08b08a08d,
    0x09409309708c09508e09608a090084,
    0x08908608c09508f09208b08d08a,
    0x19b09b00007000008c08b08509908f08e09209108308a,
    0x08d08b08708909208e09608409008a,
    0x09408b08609c08d096095097085,
    0x09a09609409509c09708a092082,
    0x09c09408b08a09609508708508c097,
    0x18b08b00007900009509409309208a08c085097,
    0x09409208b09e09c08d08f08c087,
    0x09309b08e09d09608a08c085084097,
    0x09e08b09109c09908a095083,
    0x09709108608509608b09c08f08708d,
    0x09908309a08b09208209708a,
    0x08d08b09208508c09708a,
    0x09509409e08708d08a,
    0x18b08b00007900009d09509208a09e08708d,
    0x09508509b08b084090091,
    0x08708508c08f08d09509609408e09008a,
    0x08209508d09608c09208b090091,
    0x09608a09008909108b093082095,
    0x08409409608c09709008908a,
    0x08908a09708608d08f,
    0x08708c09008908a08f,
    0x09908708209008f08908a,
    0x09809009308e09d085089,
    0x08e08f09709108308b,
    0x09309008f08508208d08709808a08c09408b089084,
    0x19409400005700008b08d09009108f08e09e08a085083,
    0x39b19b28908919400029b09b38918909400006700d00018b08b19b09b08d18208218c08c18908900006b00009408c08b08909e08a098085083,
    0x09008709e09808a08508909709408c084,
    0x09909108209008f08509309808b09708c094089084,
    0x08808f08b09709009609b082,
    0x08c08409608f08b089,
    0x08d08709708909408c08409008a,
    0x08209609b08f08708c08b08a089,
    0x08e08a09b087082096089,
    0x08508d096097090089,
    0x08208908f09708b091,
    0x09909e08300000600008b09809e09209108e08f08508a,
    0x08d08709209d09008e08f08508a,
    0x09509b08a093082091096,
    0x08609b08a08509808208f089,
    0x09008609308209808a08508909108f,
    0x09208d08709708e08f090095085089,
    0x08209708b09608f089,
    0x18a08a00005b00009208d08a09708f095085089,
    0x09e09308c08d08e097096091090089087,
    0x09208d09509108f08e093089085,
    0x08b09508309609b08508f08a089,
    0x09709208b08a09309809608f095084,
    0x09108e09b09009e08b09908a084,
    0x08609409009608d08b,
    0x09009609b08a09708f088099082,
    0x09908909708209608808d09108b08f08a,
    0x08909d08f08808a08d08b,
    0x18208200000008508300006c00600009208e09909408508208f09509108b08a,
    0x09408e09008f09e08b09908a084,
    0x09a08808708208600002400009408c08208508909b08409708a] = some [] := by
  decide +kernel

-- p = 59, a1 in [6, 7], 399 certified tuples
theorem c20 : mainCheck 59 6 2
    [0x18d08d19109108a00000018d08d19109108a00001d01b00008f09609108c09c093084,
    0x08b09809709608d084,
    0x09109008f095093084,
    0x19109100005600009a08e08409309708c08909d083,
    0x19109100000018708719109109b00000018f08f00007603602c00009808608c08809609209c083,
    0x18808809b00003600008e08509709308808c09809609209c083,
    0x09009209508d09109d083,
    0x09e08e09608308d092,
    0x09308209008e09208d08f08808b09d084,
    0x09008209708a09208d09308f08b08809d084,
    0x09a08e091087099084090095,
    0x08c09708e096092083,
    0x08c09708e096092083,
    0x08d08f08308b08e097089,
    0x08c09708409308e089,
    0x08c09709308408e089,
    0x09a09208a09708308c09008f084095093,
    0x09008e08908f095084093,
    0x09009308f09408e089083,
    0x19609609b00006e00008708b08409708c09309a08e089094088,
    0x09509209409a09708f08c08e089088083,
    0x08f09508409308e089,
    0x09608a09209108b09709008f08c093083,
    0x08d09509409208c08309008a093,
    0x08409008f096094091093,
    0x19809809b00002600009a09108709408508409d08308c093098088,
    0x09709a098083088090095,
    0x09609a084087090095093,
    0x09108708c09009c08f084095093,
    0x09109c08709509008309408f08a093,
    0x09609009a09809108f08908d08b084,
    0x09009b09208909309909408e084,
    0x09008d089099095093084,
    0x08808609009e09409c08e084092,
    0x09b08b08c09d09c094090084,
    0x08e08709509a09308c098097089084,
    0x09408b08808509009509c08e084089,
    0x19a09a19109108a00001f00009b09609009409909509c08e089084,
    0x09009509308e089084,
    0x19809800000019409400000019e09e08600005e03701e00009b09408509e08b09008e09d089093088,
    0x18b08b00000009c08800007b02200008f08409e09308608309409008e08d089,
    0x09409308b08808608509c09809708e090095084092,
    0x09008d09a08f095093084,
    0x09609a08c09c098084,
    0x08f09909e09008a098084,
    0x18708700005400009609e08f083093098089084,
    0x09109508f08c09c098084,
    0x19209208a00000f00009c09b08808208e090097092096091093083,
    0x08f09a090095093084,
    0x19609619d09d09b00005600009108c085097094084093089098088,
    0x09108808c09c08309808f095093084,
    0x08508c097089098093084,
    0x19509518708719a09a08a00001f00009909c09609108f094090095084093,
    0x09b09c08808308f098084095,
    0x18d08d19109108a00000f00009909609108f09c090095084088098083,
    0x09a08308c09c08f095084093,
    0x08e091099090095084,
    0x08d09a08f095093084,
    0x09709209109409909509008c093084,
    0x09008d09a08f098095084,
    0x09108f099090095093084,
    0x09a08808308f08c09c08e089084,
    0x091099084087090095093,
    0x09009909e08f08a093083,
    0x09909009e091092093084,
    0x09008b08e09608d083,
    0x09609a09008a08d083,
    0x08e08a09309709d086082,
    0x09209a08508c09708e,
    0x08c08309309709608d,
    0x08f08b09c08608209608d,
    0x09209709b08f09d09908a086082,
    0x19e09e18b08b09400004f00008b09309008a08309608d,
    0x09308608c09709608d,
    0x08a08409708d09608e,
    0x09b09108f08d08b09609208e08a089086082,
    0x08a08409709608e08d,
    0x09a08508e09608d09708c089,
    0x08d09208909309109608409708e,
    0x08408e08d09609308c097,
    0x08209709108e08d096,
    0x09b08b09309208e08d089083,
    0x08909d09108308e09c08208d,
    0x09a09008e08309108a08d,
    0x08409008d08b08e091,
    0x08409408d08e089091,
    0x09209a08508c09708e,
    0x09308d08808208709d09609108908e,
    0x09009508e096092091,
    0x09809709209308f08608b08d,
    0x08209c09b08909108d083092,
    0x09009c08709608b08d,
    0x09b08709409709208d,
    0x09309908b09108409008a092,
    0x08c08b08a09708209109c090084092,
    0x08f08b08d09c086082096,
    0x09809608e08b08809308f09108d08a084,
    0x08608308b09c08409709608d,
    0x09c08e08c09209308409708d,
    0x09008b08209109308d09208a09d097084,
    0x08c08808b09509c08e09609708609d084,
    0x08e08d09d093084097,
    0x09009508309208d091,
    0x08308c09708d09608e,
    0x19009009a00002800009308208609808408d09608e,
    0x08608c09709608e08d,
    0x08809c08b08f08409608d08e,
    0x08808509c09208d09708c,
    0x18408419809808900004500008a08208308d08909209609309708e,
    0x19109100007900009209d08e08d08508c097,
    0x09a08508208e08d092093095097,
    0x09b08808609208508909c08e087095,
    0x09a08c09608d08e097084,
    0x09209109308708d08408f09508e,
    0x09b09508708c09608d08909109d097084,
    0x09b09d09009109608e087095,
    0x09708708308e08d09c082092,
    0x09008e08908608209e09b091096083092,
    0x19309300000019609600000018708700007d07904c00009c09408a09b08d091089095086,
    0x09008a08e08d091083,
    0x09909408e09008508b097092091,
    0x09408308a08f08209709608d,
    0x18808800002e00009608c08f08809d09708d08a08e084,
    0x08409309008b08e08d,
    0x08c08f09609708a086089,
    0x09a08708f09808c09708e084,
    0x09e09909208b08508209508f09d094090083093091,
    0x19109108600004a00009609409208b08708408d08f09709d091089093082,
    0x08808f09408909108d,
    0x08508f09408909108d,
    0x09508508209609308e089,
    0x09c08f09008708409408e08d097089082,
    0x18908900000019909900000019d09d00007903803600009809008f08e08d08a091093084,
    0x08d08b09108f08208e097,
    0x19b09b09900006800008a08208709d08d08408e097,
    0x08e08608a09708d091,
    0x08f08609408909108d,
    0x08308e08c08909108f082097,
    0x08f094083089091097,
    0x19b09b09900005800009e09209309109608f08e09708908d084,
    0x08d09608908409209708b091,
    0x09608b08e08f09509309b088092083089,
    0x18408418208208500004c00008209d08b08608d08e089,
    0x18b08b00000018908900000019809800007b07902e00009109008b08508409d08f08d08e09708c083,
    0x09909008508f08a093091,
    0x18808800005c00009e08d09509209008a08508c093,
    0x19a09a00007c00008d08b08909808a090083091,
    0x08f09209109008508a093,
    0x19509509a08808408300000a00008f09108b09009209308a,
    0x09808408709b08809209308b08d,
    0x18508508409d09b09800002200009d09808e08908708509309508f09708d092082,
    0x09409208e08809708a09308f08709808208d,
    0x08808409208c09609409809008308d,
    0x08a08909c098088092,
    0x19809800005a00008e08708908509709309b082092,
    0x08909108d09b088092,
    0x09b09309208408a09009408909108d083,
    0x087086091098084090094096,
    0x09009609408e09309d084,
    0x08709409609308e089,
    0x08b08708209309608e089,
    0x08908709208f09309109008a098084,
    0x19909900005000009e09509a09708f08c08a08508e089,
    0x08600007e00008e08b09908509209109308a,
    0x18408400002e00009208708509a08308f08a093,
    0x09a09609008b09709509108609408508e08a08f08c098084,
    0x08f09009608b08d084,
    0x08e09708f08b08d084,
    0x08d098090094096084,
    0x09009608f08b08d084,
    0x09008c08b09d08d08e098097089084,
    0x08f08709409209708d,
    0x09c08608409009608b08d,
    0x18d08d09408b00004300008308609108809809209b08d08f089082,
    0x08f08709408e09708d,
    0x08a08609109c09408409708d082096,
    0x09808a08b09b09608d084,
    0x09108d09609709808e094089084,
    0x09209109809708908b08d084,
    0x09708f09409608d084,
    0x09109709609c093092090094089084,
    0x08309b08e08808f08b08d,
    0x09808708408d090094096,
    0x18808800001600008808f09908c08e09609708d08a084,
    0x18d08d18e08e08b09000002300009108d08c09008808609c094084092,
    0x09508e08d08c09b09e09709908a084,
    0x09609209d08e090094093089084,
    0x08b09709309009409d092084,
    0x09909308c09808708908e082097,
    0x09708809309608e08d,
    0x08409309008b08d08e,
    0x09608609b08b08e088093092089,
    0x09a08509508f08c00001700009e09008f08208708b09208e089,
    0x09e08b09308409608d08e,
    0x08d08509b08b08e088093092089,
    0x08f09809008a093091092084,
    0x18208208600005400009e09d09c08308209109309808e09408f097089084,
    0x08309309209708b08d091,
    0x08609b09508809608d091,
    0x09b08d08c09108409709308f089095088,
    0x08c08709e08d085091082099095097093084,
    0x09108f08c08908e093084097,
    0x08509109708f08a093,
    0x09308609408d098096084,
    0x09709409808d096084,
    0x09c08808708a09a08509708c09308908e,
    0x08b08908609409c08d08409608e,
    0x09408e08409308f08c089098092088,
    0x08d09a08c08509309609208a098084,
    0x09609308409209e090091083,
    0x08809b08e08a09e090091083,
    0x09608808408209e08f08609408d08e,
    0x09108d09a09908f09e098084,
    0x19609600000018508500000019009000007905805400009808708509708f08e08809e09d092084,
    0x09509308508308b09209709108708408909c09608e,
    0x08609408f08e08d096095097,
    0x08e08808508d08909108f09508c098084,
    0x09108d08f09e098084,
    0x09a08d08f09e097098084,
    0x08c09809108408d096,
    0x08308e08d09c09708709e08f082,
    0x09608708d08309109208a097,
    0x19909908500005800009108b08608409609209708d08909b083,
    0x19909908500003000008e08b08209e09008308d091,
    0x19809808400000019609600006a03d00008308d08409708f09308e09e08509c082,
    0x09308309109909e08d088,
    0x09909a09e08708209708e089,
    0x08209609708909308e,
    0x09108309708c08e08909308f08d09e084,
    0x09608c09808508e089093095097,
    0x09809208809109009308e09c085089084095,
    0x09a09108f08c097098084,
    0x09b08b08a09908300006500009909108d08f09709808e095084,
    0x09508608508409c09409609308e089,
    0x19a09a18a08a18808819709719209218d08d09d00000019109100007905600009308f08709708908d08e09e08309b082,
    0x19109100006e00009809908709e08d08908f08a08e083,
    0x09c09008d08a08208709b09109e089088092,
    0x09609009909e093083,
    0x09208709a08209609e08e08d091083,
    0x09709408409c08708208309d08909609108e08d,
    0x08b08809109b096083092,
    0x08b08609508d09b088092089,
    0x19309300000019609600000018708700007d06d04800009c09309009408509e08309208d091089,
    0x08f09809709309109209e083,
    0x09c09d08208709808609409108e089,
    0x09108409308209709e08e096092083,
    0x09a09608d09709909109009309e084,
    0x19609600000018508500000019009000007905805400009c08709708d08309e09d092084,
    0x09708308408709c09d08809509209108d,
    0x08909809408308f08c,
    0x08a08f09308309008c,
    0x18408409e00003f00009108708909a08e08b08d09008c08309d082,
    0x18408409e00003f00009908c09009208d08a09d083,
    0x08d08b09709a08e08908608c08f082,
    0x09c08b09309708c08908e082,
    0x18408418508509e00001f00009808f08c09709008908309a08b08e082,
    0x08608208f08d08b09509309708c089,
    0x08a09308d09208309508c090,
    0x09009308b08308c098082095,
    0x09408308a08608908e09909608c08f082,
    0x08c09a09808609c096082,
    0x09208e08a08b09609808c08608f09c082,
    0x19309300000019309300001d01600009808a08708309908d08408f095093089,
    0x18608600006c00009909608d08f08a09508309008c08b,
    0x08609608d09209108b095093090,
    0x09c08b08e08909309708c090082,
    0x09e09c09708b09809308908309508c08f082,
    0x08608209708b09309008c089095,
    0x08b08d092095099083,
    0x08f08b09908d083092095,
    0x08d08a093090099083,
    0x09109508409409308c090,
    0x08c09008d09209d08308b,
    0x19709709e00000f00009809309108908508a09a09708c08f08e082,
    0x09709408d08508c09009d08a08b083,
    0x09609108408208b09a09208d083090,
    0x18808800003600009e09408d08308e096092,
    0x08b09909208408c090,
    0x09708309208d08a08b09509008c088,
    0x08908e08b09609208f08c095083,
    0x09709009908e08709209608a08b083,
    0x18408400003600009108608f08409909609508b08a,
    0x19709708900000018408400006702e00009609309008908e08a09209e08c095087,
    0x18408400000018a08a08e08b00007e03100008409e08708d09c08e086092,
    0x18808800002e00008c09c09508308e096092,
    0x18408400001e00008409c09508308e096092,
    0x18808800001e00009c08908b09509609208c08e08a087,
    0x18208208908509e09700000700009208509009709308c08f08709509c082,
    0x08f08c08709d08a09208d08b083099082,
    0x18208209e09700000700009209508308d08a08b08c08709908f082,
    0x09d08f08c08b08d083095099087092,
    0x08509e08d08c09708308b092,
    0x18608618208209b00000700008e08b09009b08d08c09e099092083,
    0x09408e08a08d09208c08b09e090091083,
    0x08e08d08308f08c089,
    0x08d08308b08e08c089,
    0x09308f08508e08908c,
    0x09608f08608a08309009309d082,
    0x09d08708309008b09508d08f08c09a082,
    0x09008e08d08308f08908c,
    0x08408e08908c090093,
    0x08308d08b08e08908c,
    0x09608a08d09d09009309a083,
    0x09808308608f08e08c089,
    0x09409009308f08c089,
    0x08408d08b08e097089,
    0x09108e09709408d08c08908608208f,
    0x08309609708a09308f,
    0x18f08f18b08b18408418d08d09900005a00009608b08609808409a08e08208c,
    0x08c09408d08608f089,
    0x18708718408400000018708718408400004a02a00008309808408b08e08c089,
    0x08409a08d08209408f08c,
    0x08d08308909a08b08e090093082,
    0x09508e08d08308f08c089,
    0x08d08b08308f08e097089,
    0x09e08e09709a08608208f,
    0x09108d09408b08e08308f08908c,
    0x09009808308509408f089,
    0x08d09108b09408e08908308f08c,
    0x09108d08908309408f08c,
    0x19809818d08d09900006a00009e09008409d08d08e08608f08c089,
    0x08d08608b08e08c089,
    0x09b19809819609609900002a00009108608408309008e08d08209d09408f08c089,
    0x08f08a09d09908308c,
    0x09409008d08608f08c089,
    0x09308508c09708e089,
    0x09708e08a09308308f,
    0x09408f08c090093089,
    0x09008d08608f08c089,
    0x09608e09009908f089083,
    0x09409708a08c09009308908f083,
    0x09809308308b08f08e089,
    0x09408c09d09308d082090,
    0x08d08a09308309008c,
    0x09b09108808f09608a083093090,
    0x18608600000019009008408300007000a00008b08709d09608a09908308c,
    0x09c08708208f09309008c,
    0x09208508209909009d08f08308b08c,
    0x08409a08d08209408f08c,
    0x19709700004f00009309c08d08908b08f08c088,
    0x19109109600004f00009909409109008e08808f08908a08d08b08c083,
    0x09d08808208a09409008f08e089093,
    0x09a08a09408f08b09108e083,
    0x08308e08a09308b08f,
    0x09609808909708e08f09308a083,
    0x09109408e08908b08808f,
    0x08a09808509008409308e089094,
    0x08e09709a08d08209408f,
    0x19609609b00005800008d08a08209a08e08309408f,
    0x08b08209709208c09908a08e083094,
    0x08b08a09909408808f,
    0x09909609209709109408c090098083,
    0x08a09909408808f08e089083,
    0x18408409c00001e00008709809508508e089094,
    0x09408b08808f08e089,
    0x08c09308d092083090,
    0x09008f08508a09308c,
    0x09709d08408708d092090,
    0x09709609508f08c08508a093,
    0x08d09809208409008c,
    0x19009009208a00001300009609509008408a09808f08308c08b,
    0x09208a08f09308409008c,
    0x09508f09808408508b09308a08c,
    0x09708f08d08c08a093083090,
    0x09608d09b088083093090,
    0x08a08b09508f09808309008c,
    0x08c08d08a098083090,
    0x18308308400001a00009908d08309008f08508c08a093,
    0x09009409b08709608f08a093,
    0x08e08d09208309008c,
    0x09708f08d08c09008508a093,
    0x08d09309208309008c,
    0x08a09809508409008f09308c,
    0x09408d08c085093092090,
    0x09509009808f08309308d08a08b08c,
    0x083094097093092090,
    0x08e09108f08809508d09209309008c,
    0x09808e094092084090,
    0x09d08b08609508c08d09308e087089094,
    0x08d09909009c09108709808c09408b084,
    0x09109d08c093084090,
    0x19409400000018908900007103300009b08d08c08508b08e088093090094089,
    0x08c08409708d083091093090,
    0x09808e089087094090,
    0x09709409d092084090,
    0x18608609b09208e08a00000b00008e08c09a09e09209609109308b08f087,
    0x09609108b09c09008c09508f098084,
    0x08b08409508f09808709609108c,
    0x09008509408a08f093,
    0x09909708f08709608309008c08a093,
    0x09708509809408a09308c090083,
    0x18708700002600009908809408f08e08a089087,
    0x18408400002e00009909708c09508308f08a093,
    0x09e09709109008c08708f08a093,
    0x08a09c084095094093,
    0x09309209509608409009108c,
    0x18f08f08300001600008709d09009a09408808e08a084,
    0x09b08f08b08808709508909009408e08a,
    0x19709718208219d09d00000018b08b09d00007b07900009608908c09e08409709509308a083] = some [] := by
  decide +kernel

-- p = 59, a1 in [8, 10], 386 certified tuples
theorem c21 : mainCheck 59 8 3
    [0x08909608a08d08b082,
    0x09709909208e08a082,
    0x38618600028608600002c01600019609619209219009018808809e00003f00008d08b09608e09108c08909d082,
    0x19609619109118f08f18808819b09b00003f00008a08c08e08b09008d09d082,
    0x09309708f08509508a08d09d082,
    0x08c09008b09508a08d082,
    0x08e09a09609008d083,
    0x28608600038618600005604c00019609618e08e18908918508508409e00001f00009308b09108909509d08a08d083,
    0x19609619209219109119009008409e00001f00009509109908c09008d09d083082,
    0x09d08f08b08309609508d,
    0x19809818408418608618208209b09900006a00008908408f09d09109708e08c082,
    0x08a08d09108b08e082,
    0x09608b09308508c09708e,
    0x08b09a08508c09708e,
    0x09108f08708509708d09508c08909d086,
    0x08b09408c09708a08d082,
    0x09d09c08909308c098095082,
    0x19409418808809e00001f00009709b09108909d08a082,
    0x09308909108c09808a092095082,
    0x18308300007400009308f08409d08c09008e09608a082,
    0x18e08e00002d00008908608b08e09609008208d08a,
    0x09e09108e08b09c093090082,
    0x08b08a09208e09c08c098093095090082,
    0x09a09709609208508f09308308c098082095,
    0x09709608f08d09308b08208a098085095,
    0x18308300000019409418608619809819d09d19509518d08d09b00005403600009309708f08d09508409d08c09008a,
    0x19a09a00003400008f08408508209d09008a08d096095,
    0x08c09809108e08a082,
    0x09808b09308e08a08f08c089082,
    0x09408c09108908e08a082,
    0x09a09809108e08a082,
    0x09608c08909108e08a082,
    0x08e08209609708c09008a,
    0x08c09608a09209008e082,
    0x09208e08209309909009608d08a086,
    0x09508c09a09709308a08f082,
    0x08f08b09508d099086082,
    0x09309e09c08d096082,
    0x08e08c08a09708d086096,
    0x09908f09608e08a09809c08c089082,
    0x19909900007c00008f09808c09608a08208e,
    0x08c09e08a08609608e,
    0x18308300007c00009708d09e09c09008c096086,
    0x08908c09709909208e08a082,
    0x09709509008f09909608e09e08c08d086082,
    0x09909a09808208608e08a,
    0x08e09b083091095089097096094092090082,
    0x18208208300005200009a09609109709508d08f08c082,
    0x19309300000019d09d00000019109109200004f03e03d00009a08c08b08709108f08409308e09608d089,
    0x28308308428208200038318318438218200007b02a00018b08b18608618408419a09a18308300005400008409d08208d08e08a09609708c,
    0x08e08c08a09708608d096,
    0x08e08f09708a09908c089082,
    0x09108d08908a08b09309e08e096082,
    0x09709508c08b09609208e08a089082,
    0x18908909b09909108a08300004900008508f08e09608d09708c082,
    0x09a09208509c08909309e08309508f08c082,
    0x19a09a00007c00009a09708f08d09608608c09e089085095,
    0x09a09309208f08d08b08908509d08409608208a09708e,
    0x08e08d08209609308c097,
    0x18308300007a00009a08209209608d08c093095097,
    0x19609609d09008d08c00003100008c09e08b08608209308a08f08e,
    0x08e08d08209609308c097,
    0x19d09d18308318208200000018f08f08d08908c00005205100008208d094093097096,
    0x18308300000009708c00006c05100009709108c08609208f08309309e089084095,
    0x28308308428208200038318318438218200003b01200018408419a09a08818308319d09d19009000002c00009808209109508d09609709309008c,
    0x08f08d08c00006100009108508609608d092093097095,
    0x08e09909a09708a082,
    0x09c08f08c08308909109408d09708a082,
    0x09d08b09308f08e08a099083,
    0x08b08909708e08d09b09909208a083,
    0x08b09a09e08e08a083,
    0x08b08f09609209b09708a083082,
    0x19409418c08c00000019409418c08c00001b01700009008c08908d09d08b082,
    0x08c09008a08d08b082,
    0x19209218d08d18c08c18808819009009e00001f00009d09109608f09308a08d08b082,
    0x09d08d08b08208e091,
    0x08a09609008d08b082,
    0x09008909608a08d08b082,
    0x09e09708909308e09209c08b08a08d082,
    0x09408a09009608d08b082,
    0x08e08908a09209d09c08d08b082,
    0x08b08f09c08a08d082,
    0x08a09609008d08b082,
    0x09509208f08a09d09c08b08d082,
    0x08c09008e09108a08d082,
    0x09909708909309609208d08a08b082,
    0x09a09008309509608a08b08808d,
    0x19409418f08f09e00000f00009d09609c09308f08d09109908a08308b082,
    0x08c09009209d08308b,
    0x09008f08308b09609508208a08d,
    0x08c09008b08e08309d092091082,
    0x08909c08208308a08d08b,
    0x08909108e09c09209d08308b082,
    0x09109009809609308908208e,
    0x09309d08e082094097,
    0x08308c08908e08a08d,
    0x09608a09308f09708b082,
    0x09c09e09609309708e082,
    0x09209a08508c09708e,
    0x09109009808b09a08908208e,
    0x09509d08f08a08b08d09c099082,
    0x09c09309609209708308b,
    0x08d08f08c09a08a09e08208308b,
    0x09209708c09908d08e08a08f082,
    0x09308e09408508c097,
    0x08c08908608e08a08d,
    0x08209609708c09008e08d091,
    0x09708209208b08d08a,
    0x09e08e08d09909c082,
    0x18b08b00000019a09a08800007904c00008209308808e08d09e08c09208a097085,
    0x09c08909708b09208a082,
    0x08a085093092091090,
    0x08f08b09d08209608e,
    0x08209209608c08309009108a,
    0x08908609d08b08d08208a,
    0x09309508f08d08609608e,
    0x09e09a09509309208908e08c08a08f082,
    0x08d09a08a09209508909308e082,
    0x09408d08f08c09709008709109d085,
    0x09e09d09408908e08a082,
    0x08f08b09d08608e09e09408d08208a,
    0x19509500003d00009509209309109808908e08a082,
    0x09208e09608708d08c090091,
    0x09509708d08e087094092090091,
    0x09708d08b09909208a082,
    0x09308d09609008208e,
    0x08308e09008b08208d09208a,
    0x08c09e08e08708d08a,
    0x08a08208e096092090,
    0x09608208d09308c08b08a092097,
    0x09708b08d099092082,
    0x08909608308b09208a,
    0x08709409109008b08a092,
    0x08d09108308a08b092,
    0x18a08a00003300009308f08a09609108d08b082,
    0x09d08b09509c09208a082,
    0x08f08d08b09909208208a,
    0x18908918f08f18c08c00007300008f08b09509308209009108a086092,
    0x09309a09508c09709208a08f082,
    0x08a08e08d08b09d093084097,
    0x08f09d08b08d099082,
    0x09908c09209b09708a082,
    0x09d08d091083095099087092,
    0x08b08a08c08f08708d,
    0x08e08c09e09608708d,
    0x08c09e08a08609608e,
    0x09009c08608708d09608e,
    0x08d09409e08609608e,
    0x09308809408708609609508c09e090084,
    0x08d09e08709c09508609608e,
    0x09e09c09208e08a082,
    0x08608e09008b08208d09208a,
    0x08c09e08e08708d08a,
    0x08c09e09208608e08a,
    0x08c09e08709209c08d08e086,
    0x09608a08609509408e09309e08509c088,
    0x09808308209608c09008d08e08a,
    0x09509309008809608708d08c09e086,
    0x18f08f00000019809800000019009000005805402c00009309608708809509409208a09e084,
    0x09409308d08f09509608608e,
    0x09b08d08509e08709509209c086,
    0x19a09a18408418608600000018708708600006c06a00008e08c08809209309a08b09e08d082,
    0x18b08b00007900008f08409a08b09608c09e08d087,
    0x09308c09a08d09408a09b09e082,
    0x08b09609209b09e086082,
    0x18a08a00003d00009a09309208e08d09e09c082,
    0x18a08a08b00001d00009308e08a09209c08c09e082,
    0x09a09209308509708709508c09e082,
    0x19109100006d00008e08d09309908a08508c097,
    0x09408c09e09208608209308a08f08e,
    0x18b08b00006d00008e08d09309208a08508c097,
    0x09a09409209309508c087097,
    0x19109100003d00009308809a09208d08709e08c097085,
    0x19509500003900009108d08b08a09209308709e08e082,
    0x09c09008f08e09608c09e08d087,
    0x09d08f08508409909709509409609209308c08609e087,
    0x08b09409709208a082,
    0x09a09309409208a09b09e082,
    0x09a09509e08309908e08a092082,
    0x09a08d09e08309c08b08a092082,
    0x19509500001d00009509309109e09c099088085,
    0x08a09b09e099092082,
    0x09209409708e08a082,
    0x09409709208e08a082,
    0x09e08308b08d082099087092,
    0x09209409e08308e08a,
    0x09409708308b09208a,
    0x09a08d09909409208309e08e08a082,
    0x08d08a08308e09e08209c087092,
    0x09409a09e08608e08a,
    0x08a08d08708b09e083099082092,
    0x08908209608b09208a,
    0x09a08e09709109409e09208a08d087,
    0x09008a08e08d091083,
    0x09309b09e099092083,
    0x08208609b09e091096083092,
    0x19509500001d00009509409309208e08a08208609e083,
    0x09b09e08b09608309c086092,
    0x08d08c09e08208a08e096092083,
    0x08a085093092090091,
    0x08708609908b085092090091,
    0x18f08f00000019809800000019009000005805402c00009609308f08e09108908508609e09509408a,
    0x09109609d08708d08e,
    0x09908e085094092090091,
    0x09909409e09c09d087086,
    0x08b08e08c08a09309d082,
    0x18408409e00000019509518408419909900003f03d00009a09308f08d09608c089082,
    0x09d09b082083096090093,
    0x09609408c08a08f089097095093082,
    0x19109109c00000f00009108e08309309509008d09a08b082,
    0x38e18e08c28208200028e08e18c38218200006602c00019209218608618508519c09c18e08e00004f00009508e08b08c08909a090093083082,
    0x08909a082083096090093,
    0x18808800000019909900000019509509800005403e03600009708e09208209508d08c08809a09309008b,
    0x18708719809818e08e00004f00009b09409709108f09008d08908c083,
    0x19209200003700008d08c09308e098090097089083082,
    0x09009308f08208c089,
    0x09308909a08f09108209408c,
    0x08908a09609308e082,
    0x08f082097090093089,
    0x08e08208f08c08a093,
    0x08908a09708d08608f,
    0x08908209409108e09708f,
    0x08b08e08c08909a082,
    0x28508500038518500007101e00018608618508518908918b08b09900006e00008f08a08609609808208e08c,
    0x08b08e08a09308f083089,
    0x09008d08f08909a082,
    0x08909a08e09708608f,
    0x18608618508518208218a08a00007600009408909a08408d08f08e08c,
    0x08408200018418200007904e00018608619609619109119009009b09900003600008908409d08209409108d08e08f097,
    0x09909a08208908608f09d08308c,
    0x09009708908a08b09608e093082,
    0x08309608908a08208b09308e,
    0x08d08909a08208308b08e,
    0x09308508c09708f08e,
    0x08e08c08f097096093083082,
    0x08e08908f08a093083,
    0x19509509800000019909919509519209200003e02e00009408d09e08609609708f08e08b,
    0x08b08e08a09308f089083,
    0x09208b09b09d08a082,
    0x08f08e08c08a089096090082,
    0x08e09708d09008a082,
    0x08908309708e08c08d08209008a,
    0x08308b08e08908c08a,
    0x08e082089097093090,
    0x08e09708a08208d090,
    0x09408209008d09608a089,
    0x09408a08f08208908c,
    0x08f08608308a09109609b08c089082,
    0x09408c09208209009a08808a,
    0x09409208d08f090089097095093082,
    0x08c09a08d08208b095093,
    0x09208c09a08a08f097093095082,
    0x08308b08909109008208d08c092095,
    0x09408808609609308308509a08f08a08c089082,
    0x09108c098094096082,
    0x19c09c19809809a00005600009e09008909609208e08f08c09d08a082,
    0x08c098094096089082,
    0x08308b08e08c08f089,
    0x09608208c093090089,
    0x09a08209608f08c08a087089,
    0x09609708209009308e089,
    0x08209308d09609008c,
    0x18d08d09209409108b00004300008e08d08f09909708a096090089082,
    0x09409a09708f08d082,
    0x19109118b08b18a08a00000018908908e09408b00004704300008b08a08408709009608d,
    0x08c09809708e08b09409608f08d082,
    0x08a08b08208d094090096,
    0x09a09408e08c09708209008908a,
    0x09509609408409908d09708208e08a,
    0x09e08e09d09a088090093089094084,
    0x09508c09a082097093,
    0x09b08d09909608b08308e093,
    0x09a09109b08209708a,
    0x09709508908409908d09608309308a,
    0x09409a09708d08f082,
    0x08d08508f09e09508908c082,
    0x18908900000f00009408b08908f08d09708a082,
    0x08d09a08f08e085089,
    0x19509500000018508500000018408409e00005f03601f00009608509908408209d09408c08a09208b,
    0x08208f08a09309108b,
    0x09608208808b08a09d093085,
    0x08909c08509d08c09a08e08a082093,
    0x08e08f096094093091085082,
    0x19009009809509208a00001300008a08e09908d09b08508308b091,
    0x088089094090093091,
    0x09309b09909209008b08208f08908308c,
    0x08e08b08609d09108909a09209308a082,
    0x18208200000009308a00007a04300009909308d08409a08b08308f09d08e08508c,
    0x09209e09d084094090085093091,
    0x09b09609208c09e09108309008d09a08b082,
    0x08a08e09108309008d,
    0x19609600003f00009c09909308d09009b09a092085082,
    0x09609309009809509209a088085,
    0x18808800000018808800005204600009c09709208908e09008c08d09a08b088,
    0x19009000005f00009308908d08e09e09708a092082,
    0x19009000000f00009308908d09b09109009e08c083,
    0x08f09d09108b09208608209a08a093089083,
    0x19709700000019809819709709600000019a09a00007706702c00009e09509208d090091089088,
    0x18e08e18c08c18a08a19609600000019709709600007703700009a08508209808809208e090091089,
    0x09009308f08e085089,
    0x09208b08208e089094,
    0x09208808f08b08e089,
    0x09a09009309d08208e089,
    0x09108f08c082097095089093,
    0x08208f08a09309108b,
    0x09d09608a09308f097086091,
    0x09609309808f08909a08208e,
    0x08b08509d08209609109309208a,
    0x08408208b09308e089094,
    0x09c09908309a08800002600009a08408209d08709808509408c,
    0x09809709008209308f08e085089,
    0x09909608408209208f08b09108c,
    0x08f09009308e085089,
    0x08908a09609308e082,
    0x09709509809009409308e08f08508c082,
    0x09009109609308208e,
    0x18e08e08a00005900009808a09008f08e093085089,
    0x08f09009808208e089,
    0x08909a09308f08208e,
    0x18908908508200002200009609309109708e08f09e08c090089087,
    0x09009308f08e085089,
    0x09709108f09008908508c093,
    0x09509808509408f08e,
    0x08a09d090093085089,
    0x08d09a08208508f08e089,
    0x08509109709609008e089093,
    0x08908b09708e09308a08f082,
    0x09708a08e09e08d09608508308b091,
    0x09b09d090093085091,
    0x09009e09208209308a08f08e086089,
    0x08b08708608308f08209308a09d085091,
    0x08d08808b08f08e089,
    0x18908919409408208500001200008a08808309d09209e090085093091,
    0x08409e09609208508b09108c,
    0x08a09009608d08b082,
    0x08b08f09709608d09b099082,
    0x09409708908d09608208b,
    0x19909900000018908900000019d09d00005c03d01c00009909808f09508b09409208a091093084,
    0x08909d08b09308809108f08a08d082,
    0x09d08308209708b08a09308f08e091086,
    0x09909608c08509408908208f091097,
    0x19309318708709900004800008309e08a08208e09408c,
    0x08e09e08309608409209108c,
    0x09409609e09009308508e,
    0x09408809a08908f08608c,
    0x08c08a08808209408309109e090093085,
    0x09208409a08b08208e089094,
    0x09408b08808f08e089,
    0x09a09308b08709508409808508e094,
    0x09309d08f086089097091094,
    0x09b09c09e08f09a082,
    0x08208a09708d09408f,
    0x08f08208e09e090087089,
    0x08909a08209e09608309308b,
    0x09008a09b09c09e08f082,
    0x08f08908b09a08408309609209108d08c,
    0x09608f09508a08909b09e086082,
    0x09709d08408209209408b08c091,
    0x08209a08909109608f08608d,
    0x18b08b00003d00009708a09509008e09c09e082,
    0x09a09008908209709308e,
    0x09608d08708308f08508909a08208e,
    0x09309708509408f08e,
    0x08f08709e09008e082089,
    0x08608209009808508f08e089,
    0x08f08209e09008708e089,
    0x08f09708908a09b09e082,
    0x09508508308c08a09e09708f082,
    0x08400007e00008308509b09609e09708f082,
    0x08f08908a09e08208308e,
    0x09108908508e08f08a09e08b083,
    0x08f08c09e08a09308308b,
    0x09408808308609e09609708f08e08b,
    0x19009000007000008e08508309e08a09708208f,
    0x18d08d09009108b08e00000d00009c08f08708a09e097082,
    0x08a09e08908b08f08e086,
    0x09609509008f08909b08208609e083,
    0x09008e08a08509e08f083089,
    0x19109109d00001d00009609108308a08f08509709009e089086,
    0x09508209408e09008f08908a08709e086,
    0x09208208a08f08509008909409e083,
    0x09808b08808f08e089,
    0x09108b08f09408709709009e089086,
    0x18b08b00000018908900000019809800007d07902c00008608509608e09709008c09e083,
    0x09a09608208e08d097089091094086,
    0x09d08e086089091094] = some [] := by
  decide +kernel

-- p = 59, a1 in [11, 29], 211 certified tuples
theorem c22 : mainCheck 59 11 19
    [0x19909918d08d18908918508518308300007600008c09908209409208b09108a,
    0x28308300038318300007902e00018d08d18908918408418208209c09a00005600009d09008909b08c08408209209108b093,
    0x08e09109308208d08b,
    0x19208900009218900007900e00018d08d18b08b18508518408409a00007600009009d08b08d08209108a,
    0x19009018d08d18408409c09a00005600009008908409908209309108d08b08a,
    0x08209408908e08c08a,
    0x09308e08b09d08c08209209008a089,
    0x08c08a09308408708d092090,
    0x09309108a08908709208d090,
    0x28808808428208200038818818438218200006903e00018908918508518408418808818208200005600009409b09509208c08309009308a,
    0x18d08d08800002600009908209309209008908d08c08b08a,
    0x09508208f08a093091,
    0x09808309509208f08b09309108a,
    0x08409609508f09208c08208d08b09308a,
    0x09508208f08a093091,
    0x09008e09209a09808a08f08c082,
    0x19609618908918a08a00000018b08b09d09208a00005901900008f08a08c097085093090,
    0x18208200006600008f08b09b08509809508309209008c,
    0x08b09208a00004900008f08408d09e09209008509308c,
    0x08a093084091092090,
    0x18d08d19109118908900000018708708609e09700004700700009708909209a09b08a082,
    0x08a08e09108d083090,
    0x08f09208c09008a085093,
    0x09d08209109008308f08e08d08c08b08a,
    0x18808800007600008208b09509408a098091090083,
    0x19709718708718908919509519209218c08c09c00000018808800006705600008509309208b08f08c08a098095083,
    0x09a09309008f08208b08508809b08a08908c,
    0x18808800007e00009309208e08709808d09008a,
    0x08a085093092091090,
    0x28808808428208200038818818438218200003101e00018408408618208218808819509518508500002e00008f08908409208c09009808a093085,
    0x08f09209109008a085093,
    0x18208200007e00009308f08208b08509e08d08e08a08c,
    0x08208f09109209009308a,
    0x19b09b00005200009b08d084095093092091090,
    0x08c09a08b08d08808a,
    0x09a09b08209d08d08b09508808a,
    0x09508209408c09208a,
    0x09908b09508809008c092,
    0x19409400000018508509c08c00007f00700009309b09209a09c09908d082,
    0x09509409008c09a08f09708a092082,
    0x09009e08509509409708f08c09208a082,
    0x09509309209408509a08c08f08a082,
    0x08908b08f09708a082,
    0x08b09408f08e087089,
    0x08f09208b08e087089,
    0x09108c098094096082,
    0x09508d090098094096082,
    0x08a09709109808b089096094082,
    0x19b09b18f08f18b08b18a08a08309500003700008d09709108a08b089096094082,
    0x19b09b00005600009309c08c09409609008e082,
    0x09d08809009609408e08a082,
    0x19c09c09a00006c00009108b09b08209608e09309d090084,
    0x08f09d08b08c09608e08208a094089,
    0x08e08208d09109308b,
    0x18608619c09c09500000018608619c09c09500001700f00008b09c09a08908209408e,
    0x19d18b00009d08b00007f04100018f08f19b09b19009018b08b09500003f00008d08f08c08e089082094,
    0x09c08a00019c18a00007f06100018f08f19009018d08d18c08c08309500001f00008d09108e08a09b087082089096,
    0x08c08b08e093094087089,
    0x09308d09609008208e,
    0x08d09009409608208e,
    0x08a089094092084090,
    0x09309208f09408b08e087089,
    0x19b09b18908918b08b09500001f00009a08d08f08908c08208a094,
    0x09308b08909d08209608e,
    0x09e09208b09b08f08e087089,
    0x08a087089094092090,
    0x09a08b08f09408e087089,
    0x08f09d08b08908209608e,
    0x19e09e08318d08d09500000f00009308f08d09208208b08a09109b094089087,
    0x08408208b09308e089094,
    0x08408208b09408f08e089,
    0x09108f08609209d08408b08c08a094089,
    0x09a09108708608408f09d08209408e,
    0x08c09e093094087089,
    0x09208f08b08e087089,
    0x08b09b09d08708209308e089094,
    0x09609708209009308908e,
    0x09b09808708e093092095085089,
    0x09208d08809509308e089,
    0x08d09708b09109209008c093,
    0x08909709009109608e087093,
    0x09509b09809208209008e087089,
    0x097088093092089090094087,
    0x18408400002c00009408b08209909009209608e08a,
    0x09709e08c08908d08208f08408b091,
    0x09508208f08a093091,
    0x09508208f08a093091,
    0x087097092095093091,
    0x09908608509709609509d090084091,
    0x09308c09608d08a08e09009109209e087,
    0x09308909c08608f08409509409608c,
    0x08f08709e08d08609408e,
    0x08208f09309109208c090084,
    0x09309508609808508f08708409d09408c,
    0x09709e08208708c089093091094,
    0x09708d09c09e08f082,
    0x18208208500004600008f08b08809808609c08e08d09609e089082,
    0x09c08608409509409809108709608c,
    0x09708d09c09e08f082,
    0x19909919c09c08500005600008a08808309208d08609e09b089082,
    0x08608409e08f09808709608c091,
    0x09a09308a08509709608609008c09508f098084,
    0x09e08608408a08f09d09108709608c,
    0x08908409b09508c087091096,
    0x18a08a00003d00009709308f08e08d09c09e082,
    0x09a08508908e08a08f,
    0x08e08d08a09c09208509e08c082,
    0x09008508908a08f08e,
    0x09908309709008c08a082096093,
    0x18908908609c08508200002200009c08d08c08208308909b09509109209e087,
    0x09208d08a08209e08f08e093085089,
    0x18d08d00000018e08e09608a00007004500008c09709e08f094085093,
    0x08f08a08209109209e08508c093,
    0x08c08209709009109209e087093,
    0x09c08f08408d09e09209008509308c,
    0x08908209609509309409d08c087,
    0x08d09708908a09e09b082,
    0x09e08508f08908e08a,
    0x08d08609c08e08509209e09408a082,
    0x08e08a08b09e092091093085,
    0x08a08e08d083090091,
    0x09708208e08d090091,
    0x19009000002c00008509e09208208f08a093,
    0x09608209109008308f08e08d08c08b08a,
    0x09e09c08508208709d08909109608e,
    0x09508809608508609209e09b091087,
    0x09308e08708309808808f09b086089,
    0x18208208600000019909900005402c00009808f08e08b08509208c09308a09e083,
    0x08a085093092090091,
    0x08608209709608d09008c09409808e08a,
    0x18e08e08200005a00009b08d089085092090091,
    0x09508208e089091094,
    0x18408400001800008f08609008209309e09209608e08a,
    0x18408400001800008509a09208208f08a093,
    0x08608f08a09309109209e087,
    0x09508e08a09309109609b087,
    0x09c09609009208c093094095084,
    0x09c08608409e08f09d09108709608c,
    0x09708409509409d09109608c087,
    0x08b09908e09b09c09008d096082,
    0x09909509008e08c08b08909809c09108d08a097096082,
    0x09609308d08909908a09e09008b084,
    0x19109100000019b09b09900000019009000006c06a05600009008609d09b08c08e09c09408b089082,
    0x08a09009608b08d082,
    0x19509500007f00008909a09408d09708a082,
    0x19309300003f00009209108908309c08c09e08a09708b08d082,
    0x09708209409608808f08b08d,
    0x08a09009608208b08d,
    0x08c09809409608d08b082,
    0x09808b08208d094090096,
    0x19309300007b00009908f09108209408b08d084096,
    0x19109109709509300001900009808909609408d08b082,
    0x08a08b08208d090094096,
    0x18c08c00001f00009808908a09109709209008b08d084,
    0x09708209409608808f08b08d,
    0x09809609508d08c08909009309409e08a084,
    0x18a08a09300001b00009a08c08a08f08d09608b089094084,
    0x18708718608619e09e19109118b08b18408408300000019309300004c01f00009609008908d09709209809108b084,
    0x39219219b28a08a00029209209b38a18a00007f06100019009018f08f18908919309318c08c00001f00009c09709108a08209409608608d08b,
    0x19009000000018408400004704600009a09509308608c09c08b08e089090084,
    0x09508b09208d08209a08809408e08a,
    0x08b08c09e08f08d08a088,
    0x18508508300004c00009909809608d08209408809e09108909309008e084,
    0x08c08e08809109009e08408a,
    0x09d08d08c08209909508b08809e08408a,
    0x09d08208e09009609408809208a084,
    0x08f08b09b08d099092090084,
    0x08c09209309d09009e08a084,
    0x09d09708f08d09509608a08b08e089094084,
    0x18f08f00005c00009108d08b08909709309d084092090,
    0x18208200005200009208e08f08d08208a099084097,
    0x08d09409708e09b08f08b082,
    0x08e08a08d09408208b092097,
    0x09508f09a09b09909308e082097,
    0x08f09708b08d099082,
    0x18e08e18b08b18808818608618308300000019b09b08300006c04c00008909d08708609408b08508d088099082,
    0x09709608908309b08d09909308b082,
    0x19b09b00000018608619b09b08300000018908900006c04c01f00009609408509108f08408d099093088,
    0x08c09e09b08209708a,
    0x09809308e08309209509608708409908d08a,
    0x18708718508509a00004e00008e08808309b08209109708a,
    0x09309008f08e08808209508d08a094089,
    0x19109109900000019b09b19109109900007605600009609509808f08608c09e084,
    0x09509308509408208608a08c09e084,
    0x08d08a09808c09e084,
    0x09408a08c09e08f08d086,
    0x09008e08809508509808f08608c09e084,
    0x09309108c09009e084,
    0x08300007c00009208509e09509709408f09d086,
    0x18708700000019209218708708600000018a08a00006c06a03d00009909109308b09e08f08d082,
    0x09708d09c09e08f082,
    0x19209218808819a09a08300004c00009c08709508d08208a08f09e084097,
    0x08908208f08a09308b,
    0x08a09b09608308d09c09e09308b082,
    0x08b08d09c09e08f082,
    0x18b08b00007900009909809108a09e09b086082,
    0x18a08a00003d00009009708f08d09c09e082,
    0x08c09a08209708a08f,
    0x08409c09e095093097082,
    0x08909b08209708a08f,
    0x09309708f08a09e09b082,
    0x09508c09209708a08f082,
    0x09208508709b09309708f082,
    0x08e09908209708f08a,
    0x08d09c09e08f09708a082,
    0x08e09908209708f08a,
    0x09909008b09108509508f09e08a093084,
    0x18408409d00003d00009c09509308f08a08508d09109e08308209209b086,
    0x18b08b00000018c08c18b08b09d00000018708700007d03d02c00009408809e08409109509308a,
    0x09708f08a08708508909309509409e086,
    0x09108908509e09409708d086] = some [] := by
  decide +kernel

-- p = 67, a1 in [1, 1], 18 certified tuples
theorem c23 : mainCheck 67 1 1
    [0x08409909509108e08c,
    0x08409109609409508e,
    0x09908a09408909108e08c,
    0x08308a09309508f08c,
    0x08509109608f08e08a,
    0x09309509809009208c085099,
    0x08508f09108d09008a,
    0x08509108b08f08e08a,
    0x08308c09008a08e094,
    0x08308a08c09009908b,
    0x08308a08c09909008b,
    0x08208b08a09908f08c,
    0x08e09009408a08d08208c,
    0x08208e08c09508f08d,
    0x19509518a08a18508518408419d09d08700000019509518a08a18508518408419d09d08700005705600009c09008c08a08308e08d,
    0x08209208b09108e090,
    0x09308b09108d08a082098090,
    0x08209208d08a08e08c] = some [] := by
  decide +kernel

-- p = 67, a1 in [2, 2], 231 certified tuples
theorem c24 : mainCheck 67 2 1
    [0x38618608928408400028608618938418400006703400018a08a18808818508519d09d19509500005600009b09408a08609108c09709f084,
    0x08e08709a08c09509009408f09f084,
    0x38618619928408400028608609938418400002701400018808819509508219d09d19e09e18d08d00003600009b08808f09f09108409708d09608c,
    0x29709708a00039719718a00006705400019d09d18b08b1890891860860821950950000360000a009708908d08c09809e091084,
    0x09f09e08708d08c097,
    0x19509500039519500029509500002701400019d09d18a08a18708718608608219509500003803600008209b09409708d08709109f086,
    0x09f09e08708d08c097,
    0x09109f08708d08c097,
    0x0a009e08708d08c097,
    0x08d08c09a08b09809f091085,
    0x0a008709e08e08408c098,
    0x09f08f08708d08608c09709e084,
    0x09108709f08e08508c098,
    0x09f08708d08c09e097086,
    0x09108709f08e08408c098,
    0x0a009e08d08a09108408c098,
    0x18e08e00004f0000a009b08409f09108f08708609d09608c089,
    0x18a08a09500006700009e0860a009909309c09108c097084,
    0x18e08e1850850a218a08a0000370000a009608f09308409908c09708b09c088,
    0x19a09a0950000370000970960860a009809309c091084,
    0x0870a009008408c08b097,
    0x18a08a09500000018908900003702c0000a109609008608309309808b09708c09c087,
    0x19b09b00002c0000870a009208608c08b097,
    0x0a109b08d08708f08408b08c097,
    0x0870a008f08408c08b097,
    0x09f09309108208c09909e09708d088,
    0x0a009308508f08a09709108409608c09c088,
    0x09e09a08c0a109709309008b09608309109b08d088,
    0x09308f08508409f08309108609b09608b,
    0x09f09e08d09909308308c09609708509b09108b,
    0x08c08208609008308b08409308509208809f091,
    0x08a08209309909109f09708d087,
    0x09f08d08c08608a097,
    0x18b08b0000770000980930910840820a209709209609c08a086,
    0x09f08408208508c09709208609608a09b087,
    0x09e0970a209309208709f08909b08309108d09808a,
    0x09309108209f09609b09708a086,
    0x09e09909309f08309709108b08c09b086,
    0x08808209008309308d08709708a08609f091,
    0x09108e0a208509b08c08608a097,
    0x09f08309208d09a09708c09e087,
    0x0870a008c09708b099090084,
    0x0a108709d09008408b08c098,
    0x0a109d08e08808d08408b08a097,
    0x09f08b08a09a09708d087,
    0x0a108708508d08b08a098,
    0x0a108408508b09608f09e08709b086,
    0x08e0860a108508409b09108b08a097,
    0x19b09b00002c00008809e08709f09208608d08b08a098097091,
    0x08f08e08608508408b08708a09c08d08c096,
    0x08d08608809c09b08a087096,
    0x09b0930920a0097096088087,
    0x09808b08409d08d09c09909b092087,
    0x1a10a118308318208200007000009808409d09909c09409b08d087,
    0x09e08409b08c08808a08b096,
    0x19e09e00000018508508400007a02400008e0870840a108f08608509b08b08a097,
    0x38b18b09028608600028b08b19038618600005602e00019209218908918608619c09c18c08c00007900009308e08d08b08a0a1097098088087,
    0x1940940000001830830a100006c00f0000a109b08409109f08808308e09e08608c,
    0x0a109109d08e09f09e086098,
    0x0a009f08709d09a09309e08e084098,
    0x09b0a10910a008308e08909e08608c,
    0x0a209e0820a009f08708408d08a09d08c090089,
    0x09b08c0820860830a109d08d08a090089,
    0x0a10a009a08808308608409e09d095087098,
    0x0930a108809c08e0a009108308c,
    0x08e0860930a109c09108408c,
    0x09408808e0a009208408c,
    0x09308808e0a0091083097,
    0x09308709a08a09f08e092083097,
    0x18808800005600008e0860950a109c091083097,
    0x08308f0840930a008709908a097,
    0x09b09a09908608c08a,
    0x09b09a09908609708a,
    0x09b09909a08609808a,
    0x09b09908609a08c08a,
    0x09b08609809909a08a,
    0x09b09908609709a08a,
    0x0a109e09d08808a08f084099098,
    0x09d0870a008e08409a099098,
    0x09d09e08609a099097,
    0x0a109d09c08708e08409a099097,
    0x09b09a09908609708a,
    0x09b08608b09909a08a,
    0x09b09908608b09a08a,
    0x09b09908609a08b08a,
    0x09c08e08309a09909708b,
    0x09608d08c09708608a,
    0x08d08c09708609a08a,
    0x09608f08509c08e08309e08809908b08c,
    0x09b09608e08309a08c08b,
    0x09b09909808608b08c,
    0x09b08f08309a09908a08c,
    0x09608808d09908a097,
    0x18508500003c00008209b09109608e08409709e09908b,
    0x09b08e08409909a08a08c,
    0x08308d09a09909708b,
    0x09708809a09909608d08c08b,
    0x0a108709609909808d08b08c,
    0x18508500007800009c08e09609708c08d08708b,
    0x0a009908609808a08c,
    0x09909e08d08909608b09c08608a08c,
    0x09b09908609808c08a,
    0x08d09909708609a08b,
    0x08d08c08609709a08a,
    0x08d08c08609709808a,
    0x09908b09f09709109c08e083,
    0x09909b09608b09a09708a08e083,
    0x09208608309109f08708d08c08a,
    0x08e08a0860a209b08b097091083,
    0x08d09909808b09708a086,
    0x09608e09c09108508a09a08c,
    0x09c08e08308b08a09908c,
    0x0820a109008f08e00000700008e08408b08a097099,
    0x09c08e08308b08a09908c,
    0x09f09108508d09a097099,
    0x08e0890a008d08409a09808c09908b,
    0x08f0970a009809909108308b,
    0x09809608708d09908c,
    0x08c09708808d08b08a098,
    0x0a108708d09909a098,
    0x08908f0900a0094083097,
    0x08f0840830900890930a0087097,
    0x09c09609a08609b09808908a,
    0x09209108d08e0a1089088,
    0x0990970920960950940a0089088,
    0x09108f0900a1087098,
    0x09e08b08909b09408309a08a,
    0x09b09c09909a08a08d087,
    0x09a09508d09c09808708c09b085099,
    0x09809c09a09709b08908708b099,
    0x18408400006c00009b08808708209d0a109008909a08d08a,
    0x0a109a09b08608709808a,
    0x0a108b09a08609b09808908a,
    0x09b08a08e09909d08c0a209a094083,
    0x09a09708508f08708d08e0a1088,
    0x38b18b09028608600028b08b19038618600005202a00018608619c09c08318c08c19909918a08a00007900009309d08f08a0980970870a1088,
    0x08908f0900a0094083097,
    0x08f08a0860a008b08709c083096,
    0x09108e0a008609608a,
    0x08d08408b09908a087097096,
    0x09c08909608a08d08c,
    0x0a008609608d08a08c,
    0x08608b0a108e08308c08d,
    0x09e09c08409909808908e09608d08b08c,
    0x08a08d09b088089097096,
    0x09e08d09b088087097096,
    0x08d08e0a208609808a,
    0x08d08408b09908a087097096,
    0x08d09909708a09808b088,
    0x08809208d09109f08e083,
    0x08609d08d09908b09709808a087,
    0x08308a08c09709908b,
    0x08a08c08709909708b,
    0x1a10a118508518308318408400000018308300006c02c00008d08708c08308e09c09a09708b,
    0x09e09908f08d08809d08209c08509a09308c08b,
    0x0880920a108e08209908b,
    0x18f08f00005700009f08c08a08d09808b092082,
    0x08c09e09609a08608b,
    0x09909009a08c0980a108608b,
    0x09809a09c08709908b,
    0x18408400000019209218b08b18f08f18c08c18408409300007006f00009d09808308b08f09a09908d08708a,
    0x09708209d09a08c08808b08a,
    0x09708c08b09e08709909a,
    0x09909708608b08a096,
    0x38c18c09000028c08c19000005602e00019209218908918608619c09c18c08c0000790000980820910990a109709608a087,
    0x09c08909608a09a08c,
    0x09c09a08d09608a09908f08208c,
    0x0a108909608a09708d,
    0x1900900a200000018f08f18508509f00001f00f00009909409c08b08908609e08208c,
    0x09e09109b09208809a09d08308d,
    0x09808e08308b09c08d08609a,
    0x0a208b09509e09408309a08d,
    0x08f09008c08e08d08b0a1082,
    0x09f09c08d08e09b09109e08f08208c,
    0x08909f09c08c09809609908f082,
    0x09c08808209608a09908c,
    0x0860a109b09709809008808c08d,
    0x0a009c08609e09a08e08209808c,
    0x1a00a000008300018300004e0240001a00a019309319809819609618e08e09000007006f00008209e08a08d08e08b08608c,
    0x09808e08b0a209708f08408d,
    0x3a21a20821a00840002a20a21820a018400007705800018b08b18f08f09e09c0860000220000a209008209808d08b,
    0x09609208209a09e09908608b09808c,
    0x08209e09a09608d08c08608b,
    0x08e08409e09b09908608b08c098,
    0x08c0a009709308509808b,
    0x09a09808c09c08e08209908b,
    0x08909808e09f09008208d,
    0x19d09d08700005600009c09b09709609a0a208e08308d,
    0x19c09c00029c09c00039c19c00005202a00019309318d08d18c08c18b08b08219c09c00007a07900009308e08308a09809908d0a108b088,
    0x08c08e09808909f090082,
    0x09f08908c09009c08f082099,
    0x09f09d09808c09708b087099,
    0x09808c08e0a209c09208408b,
    0x09808d08a09d08908b,
    0x08709909309609f08f082,
    0x19209218f08f1880881840841830831820820a000000019209200006806700008f0860820a208d08c09609c090089,
    0x08a09809009f08708d,
    0x09809c08b08c08708a08d,
    0x09808b08c08708d08a,
    0x09808b09e08808c08a,
    0x08209709809d08a08808b,
    0x09e09808c08b09708809a08a,
    0x08808c08d09909f09609a087,
    0x09609808a09b09a08708d,
    0x19209219109118f08f18c08c18a08a19709700003f0000870a008c09908d08b090082098,
    0x08e08d09e0a008c08a087089098,
    0x0a009e08d08a08e08409a08c,
    0x0950850830a209300000700009b08909608d08b,
    0x08d09b09708909608b,
    0x09e08808d099097098,
    0x18908900005800009808409308208e08d08c0910a208b086,
    0x1890890a00000480000a208209808e08b09a08c08608d,
    0x08608b0a0091082098096,
    0x19b09b18708718408408800007600009909508709708608b09e082096,
    0x09a09909709808d08909608b,
    0x0a208709608c09a08d,
    0x08a08608d099097098,
    0x19d09d00005600009809708b09b08909108a0920930a0082,
    0x09d0870860830990920910820a208a09a08b,
    0x09108a0930900a0092085,
    0x0930840920900a208a097089,
    0x38818808628208200028808818638218200006703400018c08c18508518308319209218808800005600008c09d08b08609809108a0a2082,
    0x19209200000018d08d18b08b18808818608618508519209200007807600009d08b08c0880820a209108d09808a,
    0x18908908800005600009509009109b08f08608e08a0a2082,
    0x09d09c08909808e08a0a2083,
    0x0940880a209208309808d,
    0x0910a208809a09808d,
    0x08a08608d099097098,
    0x08e08308208d0880910a208609a,
    0x08709008a0a208e08308d,
    0x08a08608d099097098] = some [] := by
  decide +kernel

end LR8

theorem OMA.solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro p a hreg h0 hmono h6 y hy he1 he2 h8
  have h12 : a 1 ≤ a 2 := hmono (show (1 : Fin 7) ≤ 2 by decide)
  have h2h : a 2 ≤ a 6 := hmono (show (2 : Fin 7) ≤ 6 by decide)
  rcases hreg with ⟨rfl, hlo, hhi⟩ | ⟨rfl, hlo, hhi⟩ | ⟨rfl, hlo, hhi⟩
  · rcases Nat.lt_or_ge (a 1) 2 with hc | hc
    · exact LR8.leaf LR8.c0 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 3 with hc | hc
    · have ha1 : a 1 = 2 := by omega
      rcases Nat.lt_or_ge (a 2) 5 with hd | hd
      · exact LR8.leaf2 LR8.c1 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      rcases Nat.lt_or_ge (a 2) 7 with hd | hd
      · exact LR8.leaf2 LR8.c2 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c3 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 4 with hc | hc
    · have ha1 : a 1 = 3 := by omega
      rcases Nat.lt_or_ge (a 2) 5 with hd | hd
      · exact LR8.leaf2 LR8.c4 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      rcases Nat.lt_or_ge (a 2) 6 with hd | hd
      · exact LR8.leaf2 LR8.c5 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c6 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 5 with hc | hc
    · have ha1 : a 1 = 4 := by omega
      rcases Nat.lt_or_ge (a 2) 10 with hd | hd
      · exact LR8.leaf2 LR8.c7 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c8 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 6 with hc | hc
    · have ha1 : a 1 = 5 := by omega
      rcases Nat.lt_or_ge (a 2) 6 with hd | hd
      · exact LR8.leaf2 LR8.c9 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      rcases Nat.lt_or_ge (a 2) 7 with hd | hd
      · exact LR8.leaf2 LR8.c10 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c11 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 7 with hc | hc
    · have ha1 : a 1 = 6 := by omega
      rcases Nat.lt_or_ge (a 2) 8 with hd | hd
      · exact LR8.leaf2 LR8.c12 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      rcases Nat.lt_or_ge (a 2) 10 with hd | hd
      · exact LR8.leaf2 LR8.c13 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
      exact LR8.leaf2 LR8.c14 a ha1 (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    exact LR8.leaf LR8.c15 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
  · rcases Nat.lt_or_ge (a 1) 3 with hc | hc
    · exact LR8.leaf LR8.c16 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 4 with hc | hc
    · exact LR8.leaf LR8.c17 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 5 with hc | hc
    · exact LR8.leaf LR8.c18 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 6 with hc | hc
    · exact LR8.leaf LR8.c19 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 8 with hc | hc
    · exact LR8.leaf LR8.c20 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    rcases Nat.lt_or_ge (a 1) 11 with hc | hc
    · exact LR8.leaf LR8.c21 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    exact LR8.leaf LR8.c22 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
  · rcases Nat.lt_or_ge (a 1) 2 with hc | hc
    · exact LR8.leaf LR8.c23 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
    exact LR8.leaf LR8.c24 a (by omega) (by omega) h0 hmono h6 y hy he1 he2 h8
