import OMAReductions.R_OeisA111291_colton_conjecture_R2
import Mathlib

namespace OMA_COLTON_H1
open Nat Finset

def P (s n : ℕ) := ((1 <<< (s * n)) - 1) / ((1 <<< s) - 1)
def E (s n : ℕ) (f : ℕ → ℕ) := ∑ j ∈ range n, f j * 2 ^ (s * j)
lemma p2 {a b : ℕ} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) h

lemma Pg {s : ℕ} (hs : 0 < s) (n : ℕ) : P s n = ∑ j ∈ range n, 2 ^ (s * j) := by
  have h : 2 ≤ 2 ^ s := by simpa using p2 hs
  simp only [P, shiftLeft_eq, one_mul, pow_mul, ← geomSum_eq h]

lemma El {s n : ℕ} {f : ℕ → ℕ} (hf : ∀ j < n, f j < 2 ^ s) : E s n f < 2 ^ (s * n) := by
  induction n with
  | zero => simp [E]
  | succ n ih =>
    have a := ih fun j h => hf j (lt_succ_of_lt h)
    have b := mul_le_mul_right (2 ^ (s * n)) (hf n (lt_succ_self n))
    simp only [E, sum_range_succ, mul_succ, pow_add] at a ⊢
    rw [succ_mul, mul_comm (2 ^ s)] at b; omega

lemma Eb {s : ℕ} (hs : 0 < s) (n k : ℕ) {f : ℕ → ℕ} (hf : ∀ j < n, f j < 2 ^ s) :
    (E s n f).testBit k = (decide (k / s < n) && (f (k / s)).testBit (k % s)) := by
  induction n with
  | zero => simp [E]
  | succ n ih =>
    have hf' := fun j h => hf j (lt_succ_of_lt h)
    have hsp : E s (n + 1) f = (f n <<< (s * n)) ||| E s n f := by
      rw [← shiftLeft_add_eq_or_of_lt (El hf')]; simp [E, sum_range_succ, add_comm, shiftLeft_eq]
    rw [hsp, testBit_or, testBit_shiftLeft, ih hf']
    by_cases hk : k < s * n
    · have a := (div_lt_iff_lt_mul hs).mpr (mul_comm n s ▸ hk)
      simp [a, lt_succ_of_lt a, show ¬ s * n ≤ k by omega]
    · have d := (le_div_iff_mul_le hs).mpr (by rw [mul_comm]; omega : n * s ≤ k)
      simp [show s * n ≤ k by omega, show ¬ k / s < n by omega]
      by_cases e : k / s = n
      · have := div_add_mod k s; have : s * (k / s) = s * n := by rw [e]
        simp [e, show k - s * n = k % s by omega]
      · have := div_add_mod k s; have : s * (n + 1) ≤ s * (k / s) := mul_le_mul_left s (by omega)
        rw [mul_succ] at this
        have l : f n < 2 ^ (k - s * n) := (hf n (lt_succ_self n)).trans_le (p2 (by omega))
        simp [show ¬ k / s ≤ n by omega, testBit_lt_two_pow l]

lemma Eg {s n j : ℕ} (hs : 0 < s) (hj : j < n) {f : ℕ → ℕ} (hf : ∀ i < n, f i < 2 ^ s) :
    ((E s n f >>> (s * j)) &&& (2 ^ s - 1)) = f j := by
  refine eq_of_testBit_eq fun k => ?_
  rw [testBit_and, testBit_shiftRight, Eb hs n _ hf, testBit_two_pow_sub_one]
  by_cases hk : k < s
  · rw [mul_add_div hs, div_eq_of_lt hk, add_zero, mul_add_mod, mod_eq_of_lt hk]; simp [hj, hk]
  · have l : f j < 2 ^ k := (hf j hj).trans_le (p2 (by omega)); simp [hk, testBit_lt_two_pow l]

lemma Pb {s : ℕ} (hs : 0 < s) (n k : ℕ) : (P s n).testBit k = true ↔ k % s = 0 ∧ k / s < n := by
  have a : P s n = E s n fun _ => 1 := by rw [Pg hs]; simp [E]
  have b : 2 ≤ 2 ^ s := by simpa using p2 hs
  rw [a, Eb hs n k fun _ _ => by omega]; simp [testBit_one_eq_true_iff_self_eq_zero, and_comm]

def σ (s M w : ℕ) := let m := ((1 <<< s) - 1) * P (2 * s) M; (w &&& m) + ((w >>> s) &&& m)

lemma sE {s M : ℕ} (hs : 0 < s) {f : ℕ → ℕ} (hf : ∀ j < 2 * M, f j < 2 ^ s) :
    σ s M (E s (2 * M) f) = E (2 * s) M fun j => f (2 * j) + f (2 * j + 1) := by
  have hs2 : 0 < 2 * s := by omega
  have hp := p2 (show s ≤ 2 * s by omega)
  have h2p : 0 < 2 ^ s := by positivity
  have hm : ((1 <<< s) - 1) * P (2 * s) M = E (2 * s) M fun _ => 2 ^ s - 1 := by
    rw [Pg hs2, Finset.mul_sum]; simp [E, shiftLeft_eq]
  have hh (o : ℕ) (ho : o < 2) :
      ((E s (2 * M) f >>> (o * s)) &&& (((1 <<< s) - 1) * P (2 * s) M)) = E (2 * s) M fun j => f (2 * j + o) := by
    refine eq_of_testBit_eq fun k => ?_
    rw [testBit_and, testBit_shiftRight, hm, Eb hs _ _ hf, Eb hs2 _ _ (fun _ _ => by omega),
      Eb hs2 _ _ (fun j h => (hf _ (by omega)).trans_le hp), testBit_two_pow_sub_one]
    by_cases q : k / (2 * s) < M
    · by_cases r : k % (2 * s) < s
      · have d := div_add_mod k (2 * s)
        have e : o * s + k = s * (2 * (k / (2 * s)) + o) + k % (2 * s) := by ring_nf at d ⊢; omega
        rw [e, mul_add_div hs, div_eq_of_lt r, add_zero, mul_add_mod, mod_eq_of_lt r]
        simp [q, r, show 2 * (k / (2 * s)) + o < 2 * M by omega]
      · have l : f (2 * (k / (2 * s)) + o) < 2 ^ (k % (2 * s)) := (hf _ (by omega)).trans_le (p2 (by omega))
        simp [q, r, testBit_lt_two_pow l]
    · simp [q]
  have a := hh 0 (by decide); have b := hh 1 (by decide)
  simp only [zero_mul, shiftRight_zero, add_zero, one_mul] at a b
  unfold σ; dsimp only; rw [a, b]; unfold E; rw [← sum_add_distrib]
  exact sum_congr rfl fun j _ => (add_mul _ _ _).symm

lemma Em {s n : ℕ} (hs : 2 ≤ s) {f : ℕ → ℕ} (h : ∑ j ∈ range n, f j < 2 ^ s - 1) :
    E s n f % (2 ^ s - 1) = ∑ j ∈ range n, f j := by
  have hb : 4 ≤ 2 ^ s := by simpa using p2 hs
  have hm : 2 ^ s ≡ 1 [MOD 2 ^ s - 1] := by
    rw [show 2 ^ s = 2 ^ s - 1 + 1 by omega]; exact (modEq_zero_iff_dvd.mpr dvd_rfl).add_right 1
  have hr : E s n f ≡ ∑ j ∈ range n, f j [MOD 2 ^ s - 1] := by
    induction n with
    | zero => simp [E, ModEq]
    | succ n ih =>
      simp only [E, sum_range_succ] at *
      exact (ih (by omega)).add (by rw [pow_mul]; simpa using (hm.pow n).mul_left (f n))
  exact Eq.trans hr (mod_eq_of_lt h)

lemma sP (n : ℕ) (f : ℕ → ℕ) : ∑ j ∈ range n, (f (2 * j) + f (2 * j + 1)) = ∑ i ∈ range (2 * n), f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, show 2 * (n + 1) = 2 * n + 1 + 1 by omega, sum_range_succ, sum_range_succ, add_assoc]

def N : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, w => w
  | k + 1, s, K, w => N k (2 * s) K (σ s (2 ^ k * K) w)

lemma Nk (k s K C : ℕ) (hs : 0 < s) (hC : C < 2 ^ s) (f : ℕ → ℕ) (hf : ∀ j < 2 ^ k * K, f j ≤ C) :
    ∃ g, N k s K (E s (2 ^ k * K) f) = E (2 ^ k * s) K g ∧ ∑ j ∈ range K, g j = ∑ i ∈ range (2 ^ k * K), f i := by
  induction k generalizing s C f with
  | zero => exact ⟨f, by simp [N], by simp⟩
  | succ k ih =>
    have hp : 2 * C < 2 ^ (2 * s) := by
      have : 2 * 2 ^ s ≤ 2 ^ (2 * s) := by rw [← Nat.pow_succ']; exact p2 (by omega)
      omega
    have e : 2 ^ (k + 1) * K = 2 * (2 ^ k * K) := by rw [Nat.pow_succ', mul_assoc]
    have w := sE hs (M := 2 ^ k * K) (f := f) fun j h => (hf j (e ▸ h)).trans_lt hC
    obtain ⟨g, eg, sg⟩ := ih (2 * s) (2 * C) (by omega) hp (fun j => f (2 * j) + f (2 * j + 1))
      fun j h => by have := hf (2 * j) (by omega); have := hf (2 * j + 1) (by omega); omega
    exact ⟨g, by rw [N, e, w, eg, show 2 ^ k * (2 * s) = 2 ^ (k + 1) * s by rw [pow_succ]; ring], by rw [sg, sP, ← e]⟩

def ρ (K w : ℕ) := N 5 1 K w % 4294967295

lemma ρq {K w : ℕ} (hw : w < 2 ^ (32 * K)) (hK : 32 * K < 4294967295) :
    ρ K w = ∑ i ∈ range (32 * K), (w.testBit i).toNat := by
  let f := fun i => (w.testBit i).toNat
  have b : ∀ i, f i ≤ 1 := fun i => by dsimp [f]; cases w.testBit i <;> decide
  have hw0 : w = E 1 (2 ^ 5 * K) f := by
    refine eq_of_testBit_eq fun k => ?_
    rw [Eb (by decide) _ _ fun j _ => by have := b j; omega]; simp only [Nat.div_one, mod_one]
    by_cases hk : k < 32 * K
    · simp only [show k < 2 ^ 5 * K by omega, decide_true, Bool.true_and, f]; cases w.testBit k <;> rfl
    · have l : w < 2 ^ k := hw.trans_le (p2 (by omega)); simp [hk, testBit_lt_two_pow l]
  obtain ⟨g, eg, sg⟩ := Nk 5 1 K 1 (by decide) (by decide) f fun j _ => b j
  have hl : ∑ j ∈ range K, g j < 2 ^ 32 - 1 := by
    rw [sg]; have h := sum_le_sum fun i (_ : i ∈ range (2 ^ 5 * K)) => b i
    simp only [sum_const, card_range, smul_eq_mul, mul_one] at h; omega
  unfold ρ; conv_lhs => rw [hw0, eg]
  exact (Em (s := 32) (by decide) hl).trans sg

def μ (a L p : ℕ) := let y := (2 * a + p) / p; P p (L / p + 1) <<< ((max 3 (y + 1 - y % 2) * p - (2 * a + 1)) / 2)

lemma mb {a L p i : ℕ} (hp : 3 ≤ p) (ho : p % 2 = 1) (hi : i < L) :
    (μ a L p).testBit i = true ↔ p ∣ (2 * (a + i) + 1) ∧ p ≠ 2 * (a + i) + 1 := by
  let y := (2 * a + p) / p; let m := max 3 (y + 1 - y % 2); let q := (m * p - (2 * a + 1)) / 2
  have mo : m % 2 = 1 := by
    dsimp [m]; rcases max_choice 3 (y + 1 - y % 2) with h | h
    · rw [h]
    · rw [h]; omega
  have mg : 2 * a + 1 ≤ m * p := by
    have := div_add_mod (2 * a + p) p; have := mod_lt (2 * a + p) (by omega : 0 < p)
    have h1 : p * y ≤ p * m := mul_le_mul_left p (by dsimp [m]; omega)
    dsimp [y] at h1; nlinarith
  have mpo : (m * p) % 2 = 1 := by rw [mul_mod, mo, ho]
  have hq : m * p = 2 * a + 1 + 2 * q := by dsimp [q]; omega
  change (P p (L / p + 1) <<< q).testBit i = true ↔ _
  rw [testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, Pb (by omega)]
  constructor
  · rintro ⟨le, md, _⟩
    let j := (i - q) / p; have := div_add_mod (i - q) p
    have hij : i = q + p * j := by dsimp [j]; omega
    exact ⟨⟨m + 2 * j, by nlinarith⟩, by have : 3 ≤ m := le_max_left _ _; nlinarith⟩
  · rintro ⟨⟨k, hk⟩, hne⟩
    have ko : k % 2 = 1 := by
      by_contra h; have : (p * k) % 2 = 0 := by rw [mul_mod, show k % 2 = 0 by omega]; simp
      omega
    have k3 : 3 ≤ k := by rcases k with _ | _ | k <;> omega
    have yk : y ≤ k := by
      have := div_add_mod (2 * a + p) p; have h3 : p * y < p * (k + 1) := by dsimp [y]; rw [mul_succ]; omega
      have := lt_of_mul_lt_mul_left h3; omega
    have mk : m ≤ k := by dsimp [m]; omega
    let j := (k - m) / 2
    have hkj : k = m + 2 * j := by dsimp [j]; omega
    have hij : i = q + p * j := by nlinarith
    refine ⟨by omega, by rw [show i - q = p * j by omega, mul_mod_right], ?_⟩
    rw [show i - q = p * j by omega, Nat.mul_div_cancel_left j (by omega)]
    have : j ≤ L / p := (le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; omega)
    omega

def O : List ℕ :=
  let F := factorial 61
  (List.range 1600).filterMap fun k => let p := 2 * k + 3; if p ≤ 61 || Nat.gcd p F == 1 then some p else none

lemma Ok : (∀ p ∈ O, 3 ≤ p ∧ p % 2 = 1) ∧ O.Pairwise (· < ·) ∧ (∀ p, p.Prime → p % 2 = 1 → p < 3203 → p ∈ O) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p h; rw [O, List.mem_filterMap] at h; obtain ⟨k, _, h⟩ := h; dsimp at h
    split at h <;> simp at h; omega
  · refine List.Pairwise.filterMap _ (fun a b hab x hx y hy => ?_) List.pairwise_lt_range
    dsimp at hx hy; split at hx <;> simp at hx; split at hy <;> simp at hy; omega
  · intro p hp ho hl; rw [O, List.mem_filterMap]; have := hp.two_le
    refine ⟨(p - 3) / 2, List.mem_range.mpr (by omega), ?_⟩
    dsimp; rw [show 2 * ((p - 3) / 2) + 3 = p by omega]
    by_cases h : p ≤ 61
    · simp [h]
    · simp [hp.coprime_iff_not_dvd.mpr (by rw [hp.dvd_factorial]; omega)]

def Λ (a L lim : ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: ps => if p * p < lim then μ a L p ||| Λ a L lim ps else 0

lemma rb {a L lim i : ℕ} (hi : i < L) (ps : List ℕ) (hp : ∀ p ∈ ps, 3 ≤ p ∧ p % 2 = 1) (hs : ps.Pairwise (· < ·)) :
    (Λ a L lim ps).testBit i = true ↔ ∃ p ∈ ps, p * p < lim ∧ p ∣ (2 * (a + i) + 1) ∧ p ≠ 2 * (a + i) + 1 := by
  induction ps with
  | nil => simp [Λ]
  | cons p ps ih =>
    rw [List.pairwise_cons] at hs; have h0 := hp p (by simp)
    unfold Λ; split
    · next s =>
      rw [testBit_or, Bool.or_eq_true, mb h0.1 h0.2 hi, ih (fun q h => hp q (by simp [h])) hs.2]
      exact ⟨by rintro (h | ⟨q, hq, h2⟩); exact ⟨p, by simp, s, h⟩; exact ⟨q, by simp [hq], h2⟩,
        by rintro ⟨q, hq, h2, h3⟩; rcases List.mem_cons.mp hq with rfl | hq'; exact Or.inl h3; exact Or.inr ⟨q, hq', h2, h3⟩⟩
    · next s =>
      simp only [zero_testBit, Bool.false_eq_true, false_iff, not_exists, not_and]
      intro q hq qs; rcases List.mem_cons.mp hq with rfl | hq'
      · exact absurd qs s
      · have := hs.1 q hq'; nlinarith

def M (ps : List ℕ) (a L : ℕ) := let b := (1 <<< L) - 1; b ^^^ (b &&& Λ a L (2 * (a + L) + 1) ps)

lemma Mb {a L i : ℕ} (ha : 1 ≤ a) (hh : 2 * (a + L) + 1 ≤ 10240000) (hi : i < L) :
    (M O a L).testBit i = true ↔ (2 * (a + i) + 1).Prime := by
  have ⟨h1, h2, h3⟩ := Ok
  have hb : ((1 <<< L) - 1).testBit i = true := by simp [shiftLeft_eq, testBit_two_pow_sub_one, hi]
  rw [M, testBit_xor, testBit_and, hb, Bool.true_and, Bool.true_xor, Bool.not_eq_true', ← Bool.not_eq_true, rb hi O h1 h2]
  set n := 2 * (a + i) + 1
  refine ⟨fun h => by_contra fun hn => ?_, fun hp ⟨p, h, _, d, ne⟩ => ne ((dvd_prime_two_le hp (by have := (h1 p h).1; omega)).mp d)⟩
  have hp := minFac_prime (by omega : n ≠ 1)
  have sq : n.minFac * n.minFac ≤ n := by simpa [sq] using minFac_sq_le_self (by omega) hn
  have ho : n.minFac % 2 = 1 := by by_contra h; have : 2 ∣ n := (dvd_of_mod_eq_zero (by omega)).trans n.minFac_dvd; omega
  have hl : n.minFac < 3203 := by
    by_contra h; have := mul_le_mul (show 3203 ≤ n.minFac by omega) (show 3203 ≤ n.minFac by omega); omega
  exact h ⟨n.minFac, h3 _ hp ho hl, by omega, n.minFac_dvd, Nat.ne_of_lt ((not_prime_iff_minFac_lt (by omega)).mp hn)⟩

lemma Ml (ps : List ℕ) (a L : ℕ) : M ps a L < 2 ^ L := by
  have h : (1 <<< L) - 1 < 2 ^ L := by
    simp only [shiftLeft_eq, one_mul]
    have : 0 < 2 ^ L := by positivity
    omega
  exact xor_lt_two_pow h (lt_of_le_of_lt and_le_left h)

def C (ps : List ℕ) (a L : ℕ) := if L == 0 then 0 else ρ ((L + 31) / 32) (M ps a L)

lemma Cq {a L : ℕ} (ha : 1 ≤ a) (hh : 2 * (a + L) + 1 ≤ 10240000) :
    C O a L = ∑ i ∈ range L, (decide ((2 * (a + i) + 1).Prime)).toNat := by
  unfold C; by_cases hL : L = 0
  · simp [hL]
  · simp only [beq_iff_eq, hL, ↓reduceIte]; let K := (L + 31) / 32
    rw [ρq ((Ml O a L).trans_le (p2 (by omega))) (by omega), show 32 * K = L + (32 * K - L) by omega, sum_range_add]
    have z : ∑ i ∈ range (32 * K - L), ((M O a L).testBit (L + i)).toNat = 0 :=
      sum_eq_zero fun i _ => by have l : M O a L < 2 ^ (L + i) := (Ml O a L).trans_le (p2 (by omega)); simp [testBit_lt_two_pow l]
    rw [z, add_zero]
    exact sum_congr rfl fun i hi => congrArg Bool.toNat (Bool.eq_iff_iff.mpr (by simpa using Mb ha hh (mem_range.mp hi)))

def V (ps : List ℕ) (u v : ℕ) := let a := (u + 1) / 2; C ps a ((v + 1) / 2 - a)

lemma pcO {n : ℕ} (hn : 2 ≤ n) :
    n.primeCounting = 1 + ∑ i ∈ range ((n - 1) / 2), (decide ((2 * (1 + i) + 1).Prime)).toNat := by
  induction n, hn using le_induction with
  | base => decide
  | succ n hn ih =>
    rw [primeCounting, primeCounting', count_succ, ← primeCounting', ← primeCounting, ih]
    by_cases ho : (n + 1) % 2 = 1
    · rw [show (n + 1 - 1) / 2 = (n - 1) / 2 + 1 by omega, sum_range_succ, show 2 * (1 + (n - 1) / 2) + 1 = n + 1 by omega, add_assoc]
      by_cases hp : (n + 1).Prime <;> simp [hp]
    · have hnp : ¬ (n + 1).Prime := fun hp => by rcases hp.eq_two_or_odd with h | h <;> omega
      rw [show (n + 1 - 1) / 2 = (n - 1) / 2 by omega]; simp [hnp]

lemma Vq {u v : ℕ} (hu : 2 ≤ u) (huv : u ≤ v) (hv : v ≤ 10239998) :
    v.primeCounting = u.primeCounting + V O u v := by
  rw [pcO (hu.trans huv), pcO hu, V, Cq (by omega) (by omega), add_assoc]
  apply congrArg (1 + ·)
  rw [show (v - 1) / 2 = (u - 1) / 2 + ((v + 1) / 2 - (u + 1) / 2) by omega, sum_range_add]
  exact congrArg (_ + ·) (sum_congr rfl fun i _ => by rw [show 2 * (1 + ((u - 1) / 2 + i)) + 1 = 2 * ((u + 1) / 2 + i) + 1 by omega])

def U (sm : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | n + 1 => let (c, a) := U sm n; let c' := c + (sm.testBit n).toNat; (c', a ||| (c' <<< (12 * (n + 1))))

def π (sp n : ℕ) := if n < 2 then 0 else (sp >>> (12 * ((n - 1) / 2))) &&& 4095
def u0 := (U (M O 1 2047) 2047).2

lemma s12 (sm k : ℕ) (hk : k < 2048) : 1 + ∑ t ∈ range k, (sm.testBit t).toNat < 2 ^ 12 := by
  have := sum_le_sum fun t (_ : t ∈ range k) => show (sm.testBit t).toNat ≤ 1 by cases sm.testBit t <;> decide
  simp at this; omega

lemma Uk (sm n : ℕ) (hn : n < 2048) :
    let g := fun k => 1 + ∑ t ∈ range k, (sm.testBit t).toNat; U sm n = (g n, E 12 (n + 1) g) := by
  induction n with
  | zero => simp [U, E]
  | succ n ih =>
    rw [U, ih (by omega)]; dsimp only
    have hc : 1 + ∑ t ∈ range n, (sm.testBit t).toNat + (sm.testBit n).toNat =
        1 + ∑ t ∈ range (n + 1), (sm.testBit t).toNat := by rw [sum_range_succ, add_assoc]
    refine Prod.ext hc ?_
    dsimp only; rw [hc, Nat.or_comm, ← shiftLeft_add_eq_or_of_lt (El fun k h => s12 sm k (by omega)), shiftLeft_eq, add_comm]
    simp [E, sum_range_succ]

lemma πq {n : ℕ} (hn : n ≤ 4096) : π u0 n = n.primeCounting := by
  have haux (N sm : ℕ) (hN : N = 2047) (hsm : ∀ t < N, sm.testBit t = true ↔ (2 * (1 + t) + 1).Prime) :
      π (U sm N).2 n = n.primeCounting := by
    rw [congrArg Prod.snd (Uk sm N (by omega))]; unfold π; split
    · next h => rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;> decide
    · next h =>
      rw [show (4095 : ℕ) = 2 ^ 12 - 1 by decide, Eg (by decide) (by omega) (fun k hk => s12 sm k (by omega)), pcO (by omega)]
      exact congrArg (1 + ·) (sum_congr rfl fun t ht =>
        congrArg Bool.toNat (Bool.eq_iff_iff.mpr (by simpa using hsm t (by have := mem_range.mp ht; omega))))
  exact haux 2047 (M O 1 2047) rfl fun t ht => Mb (by omega) (by omega) ht

def R := 0xa59e3a1db99e3059a93997117939e7904628cfa989c3786a0483927809087da5c7acbc7800e75490729ac6ffc66d6ea6af2e688466623e63d58618cb5f5745d2fe5b1395901b56fb15504553119512e54f5704d89e4bc3e4a0e74862b46bf14520d43920420864089b3f1343da393c4463ae28399043841b36f8e35b903482133536322a8310612feb12ed3a2dc482cbad2bb842abbc29c5828d5027e9027029261ff25434246b5239a922ca322013213bd207a51fc041f0941e5571da741cfc71c5621bb231b1131a73e19dbe1946018b5118273179b11714616910160d9158db15105149651420013ada133b212cd01261211f8211917112c110c8b106821009f0fad30f52b0ef9d0ea380e50e0dfe60dad80d5eb0d1170cc5f0c7eb0c37c0bf120babf0b6800b27d0ae7c0aaa50a6bb0a30809f5c09bcd0983a094e1091a708e5908b15087fd084f60820607f1507c3e0798a076e407431071a206f1306c9106a12067b706554063280610305ed205cba05a9505898056a7054b4052ca050fc04f2b04d6d04bab04a120485d046bd0452f043a60422c040a803f2f03dcd03c6503b1b039d2038920375403612034da033b70328c0316c0304f02f4202e3702d2f02c2802b2e02a3c0294c0286202780026a3025c8024f50242c023590228f021c5021090205101fa401eeb01e3b01d8e01ce901c4501ba901b0101a77019dc01949018bd01839017b70172f016ac01625015a60152f014b901446013ce0135e012f10128c01228011c201162010f7010970103f00fde00f9100f3300edd00e9000e3c00dea00d9b00d4c00d0300cba00c7900c3400bed00bac00b6800b2a00aec00ab100a7e00a3900a02009cb009940095b00928008f5008c10088e008630083a00809007df007b100788007610073800710006e4006bc006940067600650006310060f005ed005c7005a6005860056c0054d0053300518004fd004e2004c9004ac00492004770045d004460042b00416003ff003ed003d9003c1003aa0039800388003730035f0034c0033f003290031700309002f5002e3002d5002c4002b8002ab0029a0028b0027f0027000266002580024e0023e00234

def rk (j : ℕ) := (R >>> (20 * j)) &&& 1048575
def gr (j : ℕ) := (fun m : ℕ => m + m / 40)^[j] 4096
lemma gS (j : ℕ) : gr (j + 1) = gr j + gr j / 40 := Function.iterate_succ_apply' _ j 4096
lemma gM : Monotone gr := monotone_nat_of_le_succ fun j => by rw [gS]; omega

def W (ps : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n + 1, j, x => let x' := x + x / 40; rk (j + 1) == rk j + V ps x x' && W ps n (j + 1) x'

def w (s c : ℕ) := W O c s (gr s)

lemma Wk (ps : List ℕ) (n j : ℕ) (h : W ps n j (gr j) = true) :
    ∀ i, j ≤ i → i < j + n → rk (i + 1) = rk i + V ps (gr i) (gr (i + 1)) := by
  induction n generalizing j with
  | zero => intro _ _ _; omega
  | succ n ih =>
    simp only [W, ← gS, Bool.and_eq_true, beq_iff_eq] at h
    intro i a b; by_cases e : i = j
    · subst e; exact h.1
    · exact ih (j + 1) h.2 i (by omega) (by omega)

def t0 : PLift (w 0 180 = true) := ⟨by decide +kernel⟩
def t1 : PLift (w 180 70 = true) := ⟨by decide +kernel⟩
def t2 : PLift (w 250 30 = true) := ⟨by decide +kernel⟩
def t3 : PLift (w 280 20 = true) := ⟨by decide +kernel⟩
def t4 : PLift (w 300 17 = true) := ⟨by decide +kernel⟩
def r0 : PLift (rk 0 = 1 + V O 2 4096) := ⟨by decide +kernel⟩

lemma rq {j : ℕ} (hj : j ≤ 317) : rk j = (gr j).primeCounting := by
  have hm : gr 317 ≤ 10239998 := by decide +kernel
  induction j with
  | zero => rw [r0.down, show (1 : ℕ) = (2 : ℕ).primeCounting by decide, ← Vq (by decide) (by decide) (by decide)]; rfl
  | succ j ih =>
    have ht : rk (j + 1) = rk j + V O (gr j) (gr (j + 1)) := by
      rcases (show j < 180 ∨ (180 ≤ j ∧ j < 250) ∨ (250 ≤ j ∧ j < 280) ∨ (280 ≤ j ∧ j < 300) ∨ (300 ≤ j ∧ j < 317) by omega)
        with h | h | h | h | h
      · exact Wk _ _ _ t0.down j (zero_le _) h
      · exact Wk _ _ _ t1.down j h.1 h.2
      · exact Wk _ _ _ t2.down j h.1 h.2
      · exact Wk _ _ _ t3.down j h.1 h.2
      · exact Wk _ _ _ t4.down j h.1 h.2
    rw [ht, ih (by omega), ← Vq (by have : 4096 ≤ gr j := gM (zero_le j); omega) (gM (by omega)) ((gM hj).trans hm)]

def D := 0x9c49bd9a89a099c98797897596094c94893f9309249209189098e88e08d48d38b88ac8a088888488287986786085c85885083483182882080d80c7fb7f87e97e47e07d77c87bc7a079879478077076b76876075374473872071c6ff6f46ed6e06d86cc6c96c06b76a86a069067c67866065d64b64862c6186156046005e85e05df5dc5bb5b85b45b05a058c58858556456055854f53d53c5285204f84ec4e34e24e04d14d04c84c44a049c49b4774744684604384244204083fc3f93f03e03d83d53c33ac3a83a039f38d38437837236936035c34833432131830c2eb2e82e42e02c72b82a029429128027f26c26025b24423022822522021c2131f81f41e01dd1cc1c81c21a71a41a019819518317c17116816015415014d13812c1201171081051040f30e00dc0d80cf0b40ab0a80a009908c07807507006306004803f03c02d020018014012009003002

def K (i : ℕ) := 4 * ((D >>> (12 * i)) &&& 4095)
def dF (fs : List ℕ) := (fs.dedup.map fun p => fs.count p + 1).prod
def mF (fs : List ℕ) := fs.foldl max 0

lemma dq {k : ℕ} (hk : k ≠ 0) : dF k.primeFactorsList = #k.divisors := by
  rw [card_divisors hk, ← toFinset_factors, dF, ← List.prod_toFinset _ (List.nodup_dedup _),
    show k.primeFactorsList.dedup.toFinset = k.primeFactorsList.toFinset by ext; simp]
  exact prod_congr rfl fun p _ => by rw [primeFactorsList_count_eq]

lemma mg (fs : List ℕ) (a : ℕ) : a ≤ fs.foldl max a ∧ ∀ x ∈ fs, x ≤ fs.foldl max a := by
  induction fs generalizing a with
  | nil => simp
  | cons x l ih =>
    have ⟨a, b⟩ := ih (max a x)
    exact ⟨(le_max_left _ _).trans a, fun y hy => by rcases List.mem_cons.mp hy with rfl | hy'; exact (le_max_right _ _).trans a; exact b y hy'⟩

def J := (List.range 221).all fun i =>
  let k := K i; let fs := k.primeFactorsList
  0 < k && k ≤ 10000 && k % (2 * dF fs) == 0 && mF fs ≤ 4096 && (i == 0 || K (i - 1) < k)

def gb : PLift (J = true) := ⟨by decide +kernel⟩

lemma Kk {i : ℕ} (hi : i < 221) :
    0 < K i ∧ K i ≤ 10000 ∧ 2 * #(K i).divisors ∣ K i ∧
      (K i).primeFactors.sup id ≤ mF (K i).primeFactorsList ∧ mF (K i).primeFactorsList ≤ 4096 ∧ (0 < i → K (i - 1) < K i) := by
  have h := List.all_eq_true.mp gb.down i (List.mem_range.mpr hi); simp at h
  obtain ⟨⟨⟨⟨h0, hl⟩, hd⟩, hm⟩, hc⟩ := h
  exact ⟨h0, hl, dq h0.ne' ▸ dvd_of_mod_eq_zero hd,
    Finset.sup_le fun p hp => (mg _ 0).2 p (by rw [← toFinset_factors, List.mem_toFinset] at hp; exact hp),
    hm, fun hi0 => hc.resolve_left (by omega)⟩

lemma Km : ∀ a b, a < b → b < 221 → K a < K b := by
  intro a b hab hb; induction b with
  | zero => omega
  | succ b ih =>
    have hs := (Kk hb).2.2.2.2.2 (by omega); simp only [Nat.add_sub_cancel] at hs
    by_cases h : a = b
    · subst h; exact hs
    · exact (ih (by omega) (by omega)).trans hs

def I : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, m, xm => (m, xm)
  | f + 1, q, m, xm => let x1 := xm + xm / 40; if m + 1 < 318 && x1 ≤ q then I f q (m + 1) x1 else (m, xm)

lemma Ik (f q m xm : ℕ) (hm : m < 318) (hx : xm = gr m) : (I f q m xm).1 < 318 ∧ (I f q m xm).2 = gr (I f q m xm).1 := by
  induction f generalizing m xm with
  | zero => exact ⟨hm, hx⟩
  | succ f ih =>
    unfold I; dsimp only; split
    · next h => simp at h; exact ih _ _ h.1 (by rw [gS, hx])
    · exact ⟨hm, hx⟩

abbrev T := ℕ × ℕ × ℕ × ℕ

def B (sp x0 : ℕ) : List T :=
  (List.range 221).map fun i => let k := K i; let (idx, xm) := I 317 (x0 / k) 0 4096; (k, π sp (max (mF k.primeFactorsList) (4096 / k)), idx, xm)

def S (sp x : ℕ) : List T → ℕ × List T
  | [] => (0, [])
  | (k, pc, m, xm) :: r =>
    let (s, g) := S sp x r
    let (d, p) := if k ≤ x / 2 then
      let q := x / k
      if q < 4096 then (π sp q - pc, (m, xm))
      else let p := I 2 q m xm; ((if p.2 ≤ q then rk p.1 else 0) - pc, p)
      else (0, (m, xm))
    (s + d, (k, pc, p.1, p.2) :: g)

def H (sp : ℕ) : ℕ → ℕ → ℕ → List T → Bool
  | 0, _, _, _ => true
  | n + 1, j, x, gs => let (s, g) := S sp x gs; rk (j + 1) ≤ 2 * (307 + s) && H sp n (j + 1) (x + x / 40) g

def cI (s c : ℕ) := H u0 c s (gr s) (B u0 (gr s))
def i0 : PLift (cI 0 160 = true) := ⟨by decide +kernel⟩
def i1 : PLift (cI 160 157 = true) := ⟨by decide +kernel⟩

def Q (t : T) := let (k, pc, m, xm) := t
  0 < k ∧ k ≤ 10000 ∧ 2 * #k.divisors ∣ k ∧ (max (k.primeFactors.sup id) (4096 / k)).primeCounting ≤ pc ∧ m < 318 ∧ xm = gr m

def τ (x k : ℕ) := (x / k).primeCounting - (max (k.primeFactors.sup id) (4096 / k)).primeCounting

lemma Sk (sp : ℕ) (hsp : ∀ n ≤ 4096, π sp n = n.primeCounting)
    (x : ℕ) (gs : List T) (hgs : ∀ t ∈ gs, Q t) (hnd : (gs.map Prod.fst).Nodup) :
    let r := S sp x gs
    (∀ t ∈ r.2, Q t) ∧ r.2.map Prod.fst = gs.map Prod.fst ∧ r.1 ≤ ∑ k ∈ (gs.map Prod.fst).toFinset.filter (· ≤ x / 2), τ x k := by
  induction gs with
  | nil => simp [S]
  | cons t r ih =>
    rcases t with ⟨k, pc, m, xm⟩
    obtain ⟨k0, kl, kd, hpc, hm, hx⟩ := hgs (k, pc, m, xm) (by simp)
    rw [List.map_cons, List.nodup_cons] at hnd
    have ⟨h1, h2, h3⟩ := ih (fun u hu => hgs u (by simp [hu])) hnd.2
    unfold S; dsimp only
    set dp := if k ≤ x / 2 then
      if x / k < 4096 then (π sp (x / k) - pc, (m, xm))
      else let p := I 2 (x / k) m xm; ((if p.2 ≤ x / k then rk p.1 else 0) - pc, p)
      else (0, (m, xm))
    have hdp : (dp.2.1 < 318 ∧ dp.2.2 = gr dp.2.1) ∧ dp.1 ≤ (if k ≤ x / 2 then τ x k else 0) := by
      dsimp only [dp]; split
      · split
        · exact ⟨⟨hm, hx⟩, by rw [hsp _ (by omega)]; exact Nat.sub_le_sub_left hpc _⟩
        · have ⟨m', x'⟩ := Ik 2 (x / k) m xm hm hx
          refine ⟨⟨m', x'⟩, (Nat.sub_le_sub_right ?_ pc).trans (Nat.sub_le_sub_left hpc _)⟩
          split
          · next h => rw [rq (by omega), ← x']; exact monotone_primeCounting h
          · exact zero_le _
      · simp [hm, hx]
    refine ⟨fun u hu => by rcases List.mem_cons.mp hu with rfl | hu'; exact ⟨k0, kl, kd, hpc, hdp.1.1, hdp.1.2⟩; exact h1 u hu',
      by simp [h2], ?_⟩
    rw [List.map_cons, List.toFinset_cons, filter_insert]
    have hnm : k ∉ (r.map Prod.fst).toFinset.filter (· ≤ x / 2) := by simp [hnd.1]
    by_cases hkx : k ≤ x / 2
    · conv_rhs => rw [if_pos hkx, sum_insert hnm]
      have := hdp.2; simp only [if_pos hkx] at this; omega
    · conv_rhs => rw [if_neg hkx]
      have := hdp.2; simp only [if_neg hkx] at this; omega

lemma Hk (sp : ℕ) (hsp : ∀ n ≤ 4096, π sp n = n.primeCounting)
    (n j : ℕ) (gs : List T) (hgs : ∀ t ∈ gs, Q t) (hnd : (gs.map Prod.fst).Nodup)
    (hjn : j + n ≤ 317) (h : H sp n j (gr j) gs = true) :
    ∀ i, j ≤ i → i < j + n →
      let x := gr i; let G := (Icc 1 (min 10000 (x / 2))).filter fun k : ℕ => 0 < k ∧ 2 * #k.divisors ∣ k
      (x + x / 40).primeCounting ≤ 2 * (307 + ∑ k ∈ G, τ x k) := by
  induction n generalizing j gs with
  | zero => intro _ _ _; omega
  | succ n ih =>
    simp only [H, Bool.and_eq_true, decide_eq_true_eq] at h
    have ⟨hgs', hmp, hsum⟩ := Sk sp hsp (gr j) gs hgs hnd
    intro i a b; by_cases hi : i = j
    · subst i; dsimp only
      have hsub : (gs.map Prod.fst).toFinset.filter (· ≤ gr j / 2) ⊆
          (Icc 1 (min 10000 (gr j / 2))).filter fun k : ℕ => 0 < k ∧ 2 * #k.divisors ∣ k := by
        intro k hk; simp only [mem_filter, List.mem_toFinset, List.mem_map] at hk
        obtain ⟨⟨t, ht, rfl⟩, hkx⟩ := hk; have ⟨h0, hl, hd, _, _, _⟩ := hgs t ht
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h0, le_min hl hkx⟩, h0, hd⟩
      have hsum2 := sum_le_sum_of_subset_of_nonneg (f := τ (gr j)) hsub fun _ _ _ => zero_le _
      rw [← gS, ← rq (by omega)]
      exact h.1.trans (Nat.mul_le_mul_left 2 (Nat.add_le_add_left (hsum.trans hsum2) 307))
    · rw [← gS] at h; exact ih (j + 1) _ hgs' (hmp ▸ hnd) (by omega) h.2 i (by omega) (by omega)

lemma Bk (sp : ℕ) (hsp : ∀ n ≤ 4096, π sp n = n.primeCounting) (x0 : ℕ) :
    (∀ t ∈ B sp x0, Q t) ∧ ((B sp x0).map Prod.fst).Nodup := by
  constructor
  · intro t ht; rw [B, List.mem_map] at ht; obtain ⟨i, hi, rfl⟩ := ht
    have ⟨h0, hl, hd, hs, hm, _⟩ := Kk (List.mem_range.mp hi)
    have hv := Ik 317 (x0 / K i) 0 4096 (by decide) rfl
    dsimp only [Q]; generalize I 317 (x0 / K i) 0 4096 = ptr at hv ⊢; rcases ptr with ⟨idx, xm⟩
    refine ⟨h0, hl, hd, ?_, hv.1, hv.2⟩
    rw [hsp _ (max_le hm (div_le_self _ _))]; exact monotone_primeCounting (max_le_max hs le_rfl)
  · unfold B; rw [List.map_map]
    have hc : (Prod.fst ∘ fun i => let k := K i; let (idx, xm) := I 317 (x0 / k) 0 4096; (k, π sp (max (mF k.primeFactorsList) (4096 / k)), idx, xm)) = K := by funext; rfl
    rw [hc, List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb he; rw [List.mem_range] at ha hb
    rcases lt_trichotomy a b with h | rfl | h
    · exact absurd he (Nat.ne_of_lt (Km a b h hb))
    · rfl
    · exact absurd he.symm (Nat.ne_of_lt (Km b a h ha))

theorem sol :
    ∀ j < 317,
      let x := (fun m : ℕ => m + m / 40)^[j] 4096
      let G := ((Finset.Icc 1 (min 10000 (x/2))).filter (fun k : ℕ => 0 < k ∧ 2 * k.divisors.card ∣ k))
      (x + x/40).primeCounting ≤ 2 * (307 + (∑ k ∈ G, ((x/k).primeCounting - (max (k.primeFactors.sup id) (4096/k)).primeCounting))) := by
  have hsp : ∀ n ≤ 4096, π u0 n = n.primeCounting := fun _ hn => πq hn
  intro j hj; by_cases h : j < 160
  · have ⟨a, b⟩ := Bk u0 hsp (gr 0); exact Hk u0 hsp 160 0 _ a b (by decide) i0.down j (zero_le j) h
  · have ⟨a, b⟩ := Bk u0 hsp (gr 160); exact Hk u0 hsp 157 160 _ a b (by decide) i1.down j (by omega) (by omega)

end OMA_COLTON_H1

theorem OMA.solution : OMA.R_OeisA111291_colton_conjecture_R2.H1 :=
  OMA_COLTON_H1.sol
