import FormalConjectures.GreensOpenProblems.«15»
import Mathlib

/-!
# Proof of Ben Green's Open Problem 15

Constructs a 136-Lipschitz function `F : ℕ → ℤ` whose graph is 3-AP-free, via
a 4-uniform 6-letter substitution and finite-state descent invariant (Kohlmeyer–Kruer).
-/

namespace OMA.Green15Proof

open scoped NNReal

def H (a : Fin 6) (r : Fin 4) : Fin 6 :=
  (![![0, 2, 0, 1], ![0, 4, 0, 1], ![0, 2, 5, 1],
      ![5, 4, 0, 3], ![5, 2, 5, 3], ![5, 4, 5, 3]] : Fin 6 → Fin 4 → Fin 6) a r

def w (a : Fin 6) : ℤ := ![0, 1, 2, 4, 5, 6] a
def q (a : Fin 6) : ℤ := ![0, 1, 3, 4, 9, 10] a
def B (a : Fin 6) (r : Fin 4) : ℤ :=
  (![![0, -3, -4, -7], ![0, -3, -1, -4], ![0, -3, -4, -1],
      ![0, 3, 5, 2], ![0, 3, 2, 5], ![0, 3, 5, 8]] : Fin 6 → Fin 4 → ℤ) a r

lemma q_bounds (a : Fin 6) : 0 ≤ q a ∧ q a ≤ 10 := by fin_cases a <;> decide
lemma B_bounds (a : Fin 6) (r : Fin 4) : -7 ≤ B a r ∧ B a r ≤ 8 :=
  (by decide : ∀ a r, -7 ≤ B a r ∧ B a r ≤ 8) a r

def digit (n : ℕ) : Fin 4 := ⟨n % 4, Nat.mod_lt _ (by decide)⟩

def u (n : ℕ) : Fin 6 := if n = 0 then 5 else H (u (n / 4)) (digit n)
termination_by n
decreasing_by omega

def G (n : ℕ) : ℤ := if n = 0 then 0 else 3 * G (n / 4) + B (u (n / 4)) (digit n)
termination_by n
decreasing_by omega

lemma u_div (n : ℕ) : u n = H (u (n / 4)) (digit n) := by
  by_cases hn : n = 0
  · subst hn; rw [u]; decide
  · conv_lhs => rw [u, if_neg hn]

lemma G_div (n : ℕ) : G n = 3 * G (n / 4) + B (u (n / 4)) (digit n) := by
  by_cases hn : n = 0
  · subst hn; rw [G, u]; decide
  · conv_lhs => rw [G, if_neg hn]

lemma u_digit (m : ℕ) (r : Fin 4) : u (4 * m + r.val) = H (u m) r := by
  rw [u_div, show (4 * m + r.val) / 4 = m by have := r.2; omega,
    show digit (4 * m + r.val) = r from Fin.ext (by have := r.2; change (4 * m + r.val) % 4 = r.val; omega)]

lemma G_digit (m : ℕ) (r : Fin 4) : G (4 * m + r.val) = 3 * G m + B (u m) r := by
  rw [G_div, show (4 * m + r.val) / 4 = m by have := r.2; omega,
    show digit (4 * m + r.val) = r from Fin.ext (by have := r.2; change (4 * m + r.val) % 4 = r.val; omega)]

lemma G_step (n : ℕ) : G (n + 1) - G n = w (u n) - 3 := by
  induction n using Nat.strongRecOn with | ind n ih =>
    let m := n / 4
    by_cases hr : n % 4 < 3
    · let r : Fin 3 := ⟨n % 4, hr⟩
      rw [show n + 1 = 4 * m + r.succ.val by change n + 1 = 4 * (n / 4) + (n % 4 + 1); omega,
        show n = 4 * m + r.castSucc.val by change n = 4 * (n / 4) + n % 4; omega, G_digit, G_digit, u_digit]
      linarith only [(by decide : ∀ a (r : Fin 3), B a r.succ - B a r.castSucc = w (H a r.castSucc) - 3) (u m) r]
    · rw [show n + 1 = 4 * (m + 1) + (0 : Fin 4).val by change n + 1 = 4 * (n / 4 + 1) + 0; omega,
        show n = 4 * m + (3 : Fin 4).val by change n = 4 * (n / 4) + 3; omega, G_digit, G_digit, u_digit,
        (by decide : ∀ a, B a 0 = 0) (u (m + 1))]
      linarith only [ih m (by omega), (by decide : ∀ a, 3 * (w a - 3) - B a 3 = w (H a 3) - 3) (u m)]

def S (n : ℕ) : ℤ := G n + 3 * (n : ℤ)
def F (n : ℕ) : ℤ := 21 * S n + q (u n) - 10

lemma F_lipschitz : LipschitzWith 136 F := by
  refine LipschitzWith.of_dist_le_mul fun m n => ?_
  have hstep (k : ℕ) : dist (F k) (F (k + 1)) ≤ 136 := by
    have hF : F (k + 1) - F k = 21 * w (u k) + q (u (k + 1)) - q (u k) := by
      simp only [F, S, Nat.cast_add, Nat.cast_one]; linarith only [G_step k]
    rw [Int.dist_eq, abs_sub_comm, ← Int.cast_sub, hF]
    have hw := (by decide : ∀ a, 0 ≤ w a ∧ w a ≤ 6) (u k)
    have hq1 := q_bounds (u k); have hq2 := q_bounds (u (k + 1))
    exact_mod_cast (abs_le.2 ⟨by omega, by omega⟩ : |21 * w (u k) + q (u (k + 1)) - q (u k)| ≤ (136 : ℤ))
  have hadd (a d : ℕ) : dist (F a) (F (a + d)) ≤ 136 * (d : ℝ) := by
    induction d with
    | zero => simp
    | succ d ih =>
      calc dist (F a) (F (a + (d + 1))) ≤ dist (F a) (F (a + d)) + dist (F (a + d)) (F (a + d + 1)) := by
            rw [← Nat.add_assoc]; exact dist_triangle _ _ _
        _ ≤ 136 * d + 136 := add_le_add ih (hstep _)
        _ = 136 * ((d + 1 : ℕ) : ℝ) := by push_cast; ring
  have hle (a b : ℕ) (hab : a ≤ b) : dist (F a) (F b) ≤ (136 : ℝ) * dist a b := by
    have hd : dist a b = ((b - a : ℕ) : ℝ) := by
      rw [Nat.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast hab)), Nat.cast_sub hab]
    simpa [Nat.add_sub_of_le hab, hd] using hadd a (b - a)
  change dist (F m) (F n) ≤ (136 : ℝ) * dist m n
  exact (le_total m n).elim (hle m n) fun h => by simpa only [dist_comm] using hle n m h

def packedIndices : ℕ → ℕ
  | 0 => 0x90703603703603080
  | 1 => 0x10102105102105010
  | 2 => 0x20205201205201020
  | 3 => 0x10102105102105010
  | 4 => 0x20205201205201020
  | 5 => 0x90703603703603090
  | 6 => 0x603030000030000603
  | 7 => 0x105000050000040105
  | 8 => 0x201000010000010201
  | 9 => 0x105000050000050105
  | 10 => 0x201000010000010201
  | 11 => 0x603030000030000603
  | 12 => 0x703000030000030703
  | 13 => 0x102020000020000102
  | 14 => 0x205050000040000205
  | 15 => 0x102020000020000102
  | 16 => 0x205050000050000205
  | 17 => 0x703000030000030703
  | 18 => 0x603030000030000603
  | 19 => 0x105000050000050105
  | 20 => 0x201000010000010201
  | 21 => 0x105000040000050105
  | 22 => 0x201000010000010201
  | 23 => 0x603030000030000603
  | 24 => 0x703000030000030703
  | 25 => 0x102020000020000102
  | 26 => 0x205050000050000205
  | 27 => 0x102020000020000102
  | 28 => 0x205040000050000205
  | 29 => 0x703000030000030703
  | 30 => 0x90703603703603090
  | 31 => 0x10102105102105010
  | 32 => 0x20205201205201020
  | 33 => 0x10102105102105010
  | 34 => 0x20205201205201020
  | 35 => 0x80703603703603090
  | _ => 0

def maskIndex (a b c : Fin 6) (A : ℤ) : Fin 10 :=
  ⟨(packedIndices (6 * a.val + b.val) / 16 ^ (3 * c.val + (A + 1).toNat) % 16) % 10, Nat.mod_lt _ (by decide)⟩

def mask (i : Fin 10) : ℕ :=
  ![0x0, 0x12492492, 0x24924924, 0x36db6db6, 0x49241249, 0x49249249, 0x5b6db6db, 0x6db6db6d, 0x7fff7fff, 0x7fffffff] i

def nextA (A : ℤ) (x y z : Fin 4) : ℤ := 4 * A + ((x.val : ℤ) - 2 * y.val + z.val)
def corr (a b c : Fin 6) (x y z : Fin 4) : ℤ := B a x - 2 * B b y + B c z
def nextD (a b c : Fin 6) (D : ℤ) (x y z : Fin 4) : ℤ := 3 * D + corr a b c x y z
def contains (m : ℕ) (D : ℤ) : Bool := decide (m / 2 ^ (D + 15).toNat % 2 = 1)

def R (a b c : Fin 6) (A D : ℤ) (e : Bool) : Bool :=
  if e then contains (mask (maskIndex a b c A)) D else decide (a = b ∧ b = c ∧ A = 0 ∧ D = 0)

def allFin {n : ℕ} (f : Fin n → Bool) : Bool := (List.finRange n).all f
lemma fromAllFin {n : ℕ} {f : Fin n → Bool} (h : allFin f = true) (i : Fin n) : f i = true :=
  List.all_eq_true.1 h i (List.mem_finRange i)

def packedCorrections : ℕ → ℕ
  | 0 => 0x0
  | 1 => 0x20a2f866000000000001c31010000000005144100000000a2cb6590080009009249249200000004004100000000025b6db6c92000000492492480000004924924924000000000000000000
  | 2 => 0x1e1ba8820000010070c40000000000105144000000020165b2ca2000000249249248048000000104004000000125b6db6c90000000492492490000004924924924000000000000000000
  | 3 => 0x434db4c100000000020c2000000000000104000000000434d34d30400009249249249248000000800020000000025b6db6c90000000492492480000004924924924000000000000000000
  | 4 => 0x4000000000000010400000000000008200000000000004100000000000000400000000000012492000000000002490000000000000000000000000000000000000
  | 5 => 0x249a48000000000430830400000000001040000000000a69a69a2000000049241249000000004100104000000025b6db6c90000000492492480000004924924924000000000000000000
  | 6 => 0x800020000000000400010000000001040041000000000000000000000000000000000000000000000000000000000000000000012490000492400024924000924900000000000000000
  | 7 => 0x800020000000000400010000000001040041000000000000000000000000000000000000000000000000000000000000000000012490000492400024924000924900000000000000000
  | 8 => 0x4000000000000010400000000000008200000000000004100000000000000400000000000000480000000000000480000000000000000000000000000000000000
  | 9 => 0x201008040200000000000000000000000010400000000201040041008024024924124920120000000000000000012492492492000000492492480000000000000000000000000000000000
  | _ => 0

def allows (src tgt : Fin 10) (off : ℤ) : Bool :=
  let m := packedCorrections src.val / 2305843009213693952 ^ tgt.val % 2305843009213693952
  decide (m / 2 ^ (off + 30).toNat % 2 = 1)

def checkBits (src tgt : Fin 10) (off : ℤ) : Bool :=
  allFin fun n : Fin 11 =>
    let D : ℤ := (-13 - off) / 3 + n.val
    let E := 3 * D + off
    if contains (mask src) D then if -15 ≤ E ∧ E ≤ 15 then contains (mask tgt) E else true else true

def checkCorr (src : Fin 10) : Bool :=
  allFin fun tgt => allFin fun i : Fin 61 =>
    let off := (i.val : ℤ) - 30
    if allows src tgt off then checkBits src tgt off else true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
lemma corrChecked (src : Fin 10) : checkCorr src = true := by
  fin_cases src <;> exact eagerReduce (Eq.refl true)

def checkRow (a b c : Fin 6) (A : ℤ) : Bool :=
  let src := maskIndex a b c A
  if src = 0 then true else
    allFin fun x => allFin fun y => allFin fun z =>
      let A' := nextA A x y z
      if -1 ≤ A' ∧ A' ≤ 1 then allows src (maskIndex (H a x) (H b y) (H c z) A') (corr a b c x y z) else true

def checkLetter (a : Fin 6) : Bool :=
  allFin fun b => allFin fun c => allFin fun p : Fin 3 => checkRow a b c ((p.val : ℤ) - 1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
lemma cert (a : Fin 6) : checkLetter a = true := by
  fin_cases a <;> exact eagerReduce (Eq.refl true)

def diffDig (x y z : Fin 4) : Bool := decide (x ≠ y ∨ y ≠ z)

lemma advance (a b c : Fin 6) (A D : ℤ) (e : Bool) (x y z : Fin 4)
    (hA : -1 ≤ A ∧ A ≤ 1) (h : R a b c A D e = true)
    (hA' : -1 ≤ nextA A x y z ∧ nextA A x y z ≤ 1)
    (hD' : -15 ≤ nextD a b c D x y z ∧ nextD a b c D x y z ≤ 15) :
    R (H a x) (H b y) (H c z) (nextA A x y z) (nextD a b c D x y z) (e || diffDig x y z) = true := by
  cases e with
  | false =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := (of_decide_eq_true h : a = b ∧ b = c ∧ A = 0 ∧ D = 0)
    exact (by decide : ∀ (a : Fin 6) (x y z : Fin 4), (-1 ≤ nextA 0 x y z ∧ nextA 0 x y z ≤ 1) →
      (-15 ≤ nextD a a a 0 x y z ∧ nextD a a a 0 x y z ≤ 15) →
      R (H a x) (H a y) (H a z) (nextA 0 x y z) (nextD a a a 0 x y z) (diffDig x y z) = true) a x y z hA' hD'
  | true =>
    let p : Fin 3 := ⟨(A + 1).toNat, by omega⟩
    have hrow := fromAllFin (fromAllFin (fromAllFin (cert a) b) c) p
    change checkRow a b c ((p.val : ℤ) - 1) = true at hrow
    rw [show (p.val : ℤ) - 1 = A by change ((A + 1).toNat : ℤ) - 1 = A; omega] at hrow
    set src := maskIndex a b c A; set tgt := maskIndex (H a x) (H b y) (H c z) (nextA A x y z)
    by_cases hm : src = 0
    · have hmem : contains (mask src) D = true := h
      simp [contains, hm, show mask 0 = 0 by decide] at hmem
    · change (if src = 0 then true else _) = true at hrow; rw [if_neg hm] at hrow
      have hedge := fromAllFin (fromAllFin (fromAllFin hrow x) y) z
      change (if -1 ≤ nextA A x y z ∧ nextA A x y z ≤ 1 then allows src tgt (corr a b c x y z) else true) = true at hedge
      rw [if_pos hA'] at hedge
      have := B_bounds a x; have := B_bounds b y; have := B_bounds c z
      set off := corr a b c x y z
      have hoff : -30 ≤ off ∧ off ≤ 30 := by unfold off corr; omega
      let i : Fin 61 := ⟨(off + 30).toNat, by omega⟩
      have hchk := fromAllFin (fromAllFin (corrChecked src) tgt) i
      change (if allows src tgt ((i.val : ℤ) - 30) then checkBits src tgt ((i.val : ℤ) - 30) else true) = true at hchk
      have hbits : checkBits src tgt off = true := by
        simpa only [show (i.val : ℤ) - 30 = off by change ((off + 30).toNat : ℤ) - 30 = off; omega, hedge, if_true] using hchk
      let lo := (-13 - off) / 3
      let n : Fin 11 := ⟨(D - lo).toNat, by unfold nextD at hD'; dsimp [lo]; omega⟩
      have hbit := fromAllFin hbits n
      have hE' : -15 ≤ 3 * D + off ∧ 3 * D + off ≤ 15 := hD'
      change contains (mask tgt) (3 * D + off) = true
      simpa only [show (-13 - off) / 3 + (n.val : ℤ) = D by change lo + ((D - lo).toNat : ℤ) = D; unfold nextD at hD'; dsimp [lo]; omega,
        show contains (mask src) D = true from h, if_true, if_pos hE'] using hbit

def A (i j k : ℕ) : ℤ := (i : ℤ) - 2 * j + k
def D (i j k : ℕ) : ℤ := G i - 2 * G j + G k
def dist3 (i j k : ℕ) : Bool := decide (i ≠ j ∨ j ≠ k)

lemma reachable (i j k : ℕ) (hA : -1 ≤ A i j k ∧ A i j k ≤ 1) (hD : -15 ≤ D i j k ∧ D i j k ≤ 15) :
    R (u i) (u j) (u k) (A i j k) (D i j k) (dist3 i j k) = true := by
  induction hs : i + j + k using Nat.strongRecOn generalizing i j k with | ind n ih =>
    by_cases hn : n = 0
    · obtain ⟨rfl, rfl, rfl⟩ : i = 0 ∧ j = 0 ∧ k = 0 := by omega
      rw [show u 0 = 5 by rw [u]; rfl, A, D, show G 0 = 0 by rw [G]; rfl]; decide
    · let I := i / 4; let J := j / 4; let K := k / 4
      have hAs : A i j k = nextA (A I J K) (digit i) (digit j) (digit k) := by simp only [A, nextA, digit]; omega
      have hDs : D i j k = nextD (u I) (u J) (u K) (D I J K) (digit i) (digit j) (digit k) := by
        unfold D nextD corr; linarith only [G_div i, G_div j, G_div k]
      rw [hAs] at hA; rw [hDs] at hD
      have hAp : -1 ≤ A I J K ∧ A I J K ≤ 1 := by
        have := (digit i).2; have := (digit j).2; have := (digit k).2; simp only [nextA] at hA; omega
      have hDp : -15 ≤ D I J K ∧ D I J K ≤ 15 := by
        have := B_bounds (u I) (digit i); have := B_bounds (u J) (digit j); have := B_bounds (u K) (digit k)
        simp only [nextD, corr] at hD; omega
      have hsp : dist3 i j k = (dist3 I J K || diffDig (digit i) (digit j) (digit k)) := by
        have ep (m n : ℕ) : m = n ↔ m / 4 = n / 4 ∧ digit m = digit n :=
          ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ => by have := congrArg Fin.val h2; change m % 4 = n % 4 at this; omega⟩
        apply Bool.eq_iff_iff.2
        simp only [dist3, diffDig, Bool.or_eq_true_iff, decide_eq_true_eq, ne_eq, ep i j, ep j k]; tauto
      rw [hAs, hDs, hsp, u_div i, u_div j, u_div k]
      exact advance _ _ _ _ _ _ _ _ _ hAp (ih (I + J + K) (by omega) I J K hAp hDp rfl) hA hD

lemma free : Set.IsAPOfLengthFree {((n, F n) : ℤ × ℤ) | (n : ℕ)} 3 := by
  rintro t ht ⟨a, d, hcard, rfl⟩
  have mg (n : ℕ) (hn : (n : ℕ∞) < 3) := ht ⟨n, hn, rfl⟩
  obtain ⟨i, hi⟩ := mg 0 (by decide); obtain ⟨j, hj⟩ := mg 1 (by decide); obtain ⟨k, hk⟩ := mg 2 (by decide)
  have hi' : ((i : ℤ), F i) = a := by simpa using hi
  have hj' : ((j : ℤ), F j) = a + d := by simpa using hj
  have hk' : ((k : ℤ), F k) = a + (d + d) := by simpa only [two_nsmul] using hk
  have hA : A i j k = 0 := by
    have := congrArg Prod.fst hi'; have := congrArg Prod.fst hj'; have := congrArg Prod.fst hk'
    simp only [Prod.fst_add] at *; unfold A; omega
  have hF : F i - 2 * F j + F k = 0 := by
    have := congrArg Prod.snd hi'; have := congrArg Prod.snd hj'; have := congrArg Prod.snd hk'
    simp only [Prod.snd_add] at *; omega
  have := q_bounds (u i); have := q_bounds (u j); have := q_bounds (u k)
  unfold F at hF
  have hS : S i - 2 * S j + S k = 0 := by omega
  obtain ⟨hij, hjk⟩ := (by decide : ∀ a b c : Fin 6, q a - 2 * q b + q c = 0 → a = b ∧ b = c) (u i) (u j) (u k) (by omega)
  have hD : D i j k = 0 := by unfold A S D at *; linarith
  have hr := reachable i j k (by omega) (by omega)
  rw [hA, hD, ← hjk, ← hij] at hr
  have hijk : i = j := by
    by_contra hij'
    have h1 : dist3 i j k = true := decide_eq_true (Or.inl hij')
    have h2 : R (u i) (u i) (u i) 0 0 true = false := (by decide : ∀ a, R a a a 0 0 true = false) (u i)
    simp [h1, h2] at hr
  subst hijk
  have hd : d = 0 := add_left_cancel (hj'.symm.trans (hi'.trans (add_zero a).symm))
  subst hd
  have hs : {x | ∃ n : ℕ, ∃ (_ : (n : ℕ∞) < 3), a + n • (0 : ℤ × ℤ) = x} = {a} := by
    ext p; simp only [smul_zero, add_zero, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, h⟩ => h.symm, fun h => ⟨0, by decide, h.symm⟩⟩
  rw [hs] at hcard; simpa using hcard.symm.le

end OMA.Green15Proof

theorem OMA.solution : type_of% @Green15.green_15 :=
  ⟨136, OMA.Green15Proof.F, OMA.Green15Proof.F_lipschitz, OMA.Green15Proof.free⟩
