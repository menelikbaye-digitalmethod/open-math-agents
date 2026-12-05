import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H3_R1_H1_R1_H1_R1
import Mathlib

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

theorem OMA.solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
