import OMAStatements.S_arxiv_2405_18079
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace OMA.Proof_arxiv_2405_18079

open OMA.S_arxiv_2405_18079

/-! ### Section 1: Pure Integer Lattice-Point Count `countS` and Small Cases -/

/-- Column height `hCol P Q i` for the open quarter-ellipse `Q^2 i^2 + P^2 j^2 < P^2 Q^2`,
with boundary endpoints `hCol P Q 0 = Q` and `hCol P Q P = 0`. -/
def hCol (P Q i : ℕ) : ℕ :=
  if i = 0 then Q
  else if i < P then Nat.sqrt ((P ^ 2 * Q ^ 2 - Q ^ 2 * i ^ 2 - 1) / P ^ 2)
  else 0

def countS (P Q : ℕ) : ℕ :=
  ∑ i ∈ Finset.Ico 1 P, hCol P Q i

lemma hCol_zero (P Q : ℕ) : hCol P Q 0 = Q := by simp [hCol]

lemma hCol_self (P Q : ℕ) (hP : 0 < P) : hCol P Q P = 0 := by
  simp [hCol, Nat.ne_of_gt hP]

lemma hCol_mem_iff {P Q i j : ℕ} (hP : 0 < P) (hQ : 0 < Q) (hi1 : 1 ≤ i) (hiP : i < P) :
    Q ^ 2 * i ^ 2 + P ^ 2 * j ^ 2 < P ^ 2 * Q ^ 2 ↔ j ≤ hCol P Q i := by
  have hi0 : i ≠ 0 := by omega
  simp only [hCol, hi0, hiP, ↓reduceIte]
  have hP2 : 0 < P ^ 2 := by positivity
  have hQ2i2_lt : Q ^ 2 * i ^ 2 < P ^ 2 * Q ^ 2 := by
    have hi2 : i ^ 2 < P ^ 2 := Nat.pow_lt_pow_left hiP (by norm_num)
    have hQ2 : 0 < Q ^ 2 := by positivity
    nlinarith
  rw [Nat.le_sqrt, Nat.le_div_iff_mul_le hP2]
  have hj2 : j * j = j ^ 2 := (sq j).symm
  rw [hj2]
  constructor
  · intro h
    have : P ^ 2 * j ^ 2 ≤ P ^ 2 * Q ^ 2 - Q ^ 2 * i ^ 2 - 1 := by omega
    linarith
  · intro h
    have : P ^ 2 * j ^ 2 ≤ P ^ 2 * Q ^ 2 - Q ^ 2 * i ^ 2 - 1 := by linarith
    omega

lemma hCol_sq_lt {P Q i : ℕ} (hP : 0 < P) (hQ : 0 < Q) (hi1 : 1 ≤ i) (hiP : i < P) :
    Q ^ 2 * i ^ 2 + P ^ 2 * (hCol P Q i) ^ 2 < P ^ 2 * Q ^ 2 :=
  (hCol_mem_iff hP hQ hi1 hiP).mpr le_rfl

lemma hCol_succ_sq_ge {P Q i : ℕ} (hP : 0 < P) (hQ : 0 < Q) (hi1 : 1 ≤ i) (hiP : i < P) :
    P ^ 2 * Q ^ 2 ≤ Q ^ 2 * i ^ 2 + P ^ 2 * (hCol P Q i + 1) ^ 2 := by
  by_contra hlt
  push Not at hlt
  have := (hCol_mem_iff hP hQ hi1 hiP).mp hlt
  omega

lemma hCol_lt_Q {P Q i : ℕ} (hP : 0 < P) (hQ : 0 < Q) (hi1 : 1 ≤ i) :
    hCol P Q i < Q := by
  by_cases hiP : i < P
  · have hlt := hCol_sq_lt hP hQ hi1 hiP
    have hQi : 0 < Q ^ 2 * i ^ 2 := by positivity
    have hP2 : 0 < P ^ 2 := by positivity
    have hsq : (hCol P Q i) ^ 2 < Q ^ 2 := by nlinarith
    nlinarith
  · simp [hCol, show i ≠ 0 by omega, hiP, hQ]

lemma hCol_sq_le {P Q i : ℕ} (hP : 0 < P) (hQ : 0 < Q) (hi : i ≤ P) :
    Q ^ 2 * i ^ 2 + P ^ 2 * (hCol P Q i) ^ 2 ≤ P ^ 2 * Q ^ 2 := by
  by_cases h0 : i = 0
  · subst h0; simp [hCol_zero]
  · by_cases hiP : i < P
    · exact le_of_lt (hCol_sq_lt hP hQ (by omega) hiP)
    · have heq : i = P := by omega
      rw [heq, hCol_self P Q hP]
      ring_nf
      exact le_rfl

lemma countS_eq_card_filter {P Q : ℕ} (hP : 0 < P) (hQ : 0 < Q) :
    countS P Q =
      ((Finset.Ico 1 P ×ˢ Finset.Ico 1 Q).filter
        (fun z => Q ^ 2 * z.1 ^ 2 + P ^ 2 * z.2 ^ 2 < P ^ 2 * Q ^ 2)).card := by
  unfold countS
  rw [Finset.card_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Finset.mem_Ico] at hi
  rw [← Finset.card_filter]
  have hsub : (Finset.Ico 1 Q).filter (fun j => Q ^ 2 * i ^ 2 + P ^ 2 * j ^ 2 < P ^ 2 * Q ^ 2) =
      Finset.Ico 1 (hCol P Q i + 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Ico]
    have hltQ := hCol_lt_Q hP hQ hi.1
    rw [hCol_mem_iff hP hQ hi.1 hi.2]
    omega
  rw [hsub, Nat.card_Ico]
  omega

lemma countS_comm {P Q : ℕ} (hP : 0 < P) (hQ : 0 < Q) : countS P Q = countS Q P := by
  rw [countS_eq_card_filter hP hQ, countS_eq_card_filter hQ hP]
  apply Finset.card_bij (fun z _ => (z.2, z.1))
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hz ⊢
    exact ⟨⟨hz.1.2, hz.1.1⟩, by linarith⟩
  · intro a _ b _ h
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hz
    refine ⟨(z.2, z.1), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]
    exact ⟨⟨hz.1.2, hz.1.1⟩, by linarith⟩

/-- Pure structurally recursive downward scan for `hCol P Q i` (no `Nat.sqrt` or division). -/
def hColDown (P2 Q2 PQ2 i : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => if Q2 * i * i + P2 * (j + 1) * (j + 1) < PQ2 then j + 1 else hColDown P2 Q2 PQ2 i j

lemma hColDown_eq {P Q i : ℕ} (hP : 0 < P) (hQ : 0 < Q) (hi1 : 1 ≤ i) (hiP : i < P) :
    ∀ m, hCol P Q i ≤ m → hColDown (P * P) (Q * Q) (P * P * (Q * Q)) i m = hCol P Q i
  | 0, hm => by simp [hColDown]; omega
  | m + 1, hm => by
    simp only [hColDown]
    have hiff : Q * Q * i * i + P * P * (m + 1) * (m + 1) < P * P * (Q * Q) ↔ m + 1 ≤ hCol P Q i := by
      have h1 : Q * Q * i * i + P * P * (m + 1) * (m + 1) = Q ^ 2 * i ^ 2 + P ^ 2 * (m + 1) ^ 2 := by ring
      have h2 : P * P * (Q * Q) = P ^ 2 * Q ^ 2 := by ring
      rw [h1, h2]
      exact hCol_mem_iff (j := m + 1) hP hQ hi1 hiP
    by_cases hlt : Q * Q * i * i + P * P * (m + 1) * (m + 1) < P * P * (Q * Q)
    · rw [if_pos hlt]
      have := hiff.mp hlt
      omega
    · rw [if_neg hlt]
      have hne : m + 1 ≠ hCol P Q i := by
        intro heq; apply hlt; exact hiff.mpr (by omega)
      exact hColDown_eq hP hQ hi1 hiP m (by omega)

lemma hCol_antitone {P Q i₁ i₂ : ℕ} (hP : 0 < P) (hQ : 0 < Q)
    (h1 : 1 ≤ i₁) (hle : i₁ ≤ i₂) (h2 : i₂ < P) :
    hCol P Q i₂ ≤ hCol P Q i₁ := by
  have hlt := hCol_sq_lt hP hQ (by omega) h2
  have hsq : i₁ ^ 2 ≤ i₂ ^ 2 := Nat.pow_le_pow_left hle 2
  have hlt1 : Q ^ 2 * i₁ ^ 2 + P ^ 2 * (hCol P Q i₂) ^ 2 < P ^ 2 * Q ^ 2 := by nlinarith
  exact (hCol_mem_iff hP hQ h1 (by omega)).mp hlt1

/-- O(P + Q) structurally recursive computation of `countS P Q` by walking `i = 1 .. P-1`
while maintaining a monotone upper bound `cur` on `hCol P Q i`. -/
def countSFastAux (P2 Q2 PQ2 : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | rem + 1, i, cur, acc =>
    let j := hColDown P2 Q2 PQ2 i cur
    countSFastAux P2 Q2 PQ2 rem (i + 1) j (acc + j)

lemma countSFastAux_eq {P Q : ℕ} (hP : 0 < P) (hQ : 0 < Q) :
    ∀ rem i cur acc, 1 ≤ i → i + rem ≤ P →
      (rem = 0 ∨ hCol P Q i ≤ cur) →
      countSFastAux (P * P) (Q * Q) (P * P * (Q * Q)) rem i cur acc =
        acc + ∑ x ∈ Finset.Ico i (i + rem), hCol P Q x
  | 0, i, cur, acc, _, _, _ => by simp [countSFastAux]
  | rem + 1, i, cur, acc, hi1, hirem, hcur => by
    have hle : hCol P Q i ≤ cur := hcur.resolve_left (Nat.succ_ne_zero rem)
    have hiP : i < P := by omega
    have hj : hColDown (P * P) (Q * Q) (P * P * (Q * Q)) i cur = hCol P Q i :=
      hColDown_eq hP hQ hi1 hiP cur hle
    have hcur' : rem = 0 ∨ hCol P Q (i + 1) ≤ hCol P Q i := by
      by_cases hr : rem = 0
      · exact Or.inl hr
      · exact Or.inr (hCol_antitone hP hQ hi1 (Nat.le_succ i) (by omega))
    simp only [countSFastAux, hj]
    rw [countSFastAux_eq hP hQ rem (i + 1) (hCol P Q i) (acc + hCol P Q i)
          (by omega) (by omega) hcur']
    have hsplit : Finset.Ico i (i + (rem + 1)) = insert i (Finset.Ico (i + 1) (i + 1 + rem)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    ring

def countSFast (P Q : ℕ) : ℕ :=
  countSFastAux (P * P) (Q * Q) (P * P * (Q * Q)) (P - 1) 1 Q 0

lemma countSFast_eq {P Q : ℕ} (hP : 2 ≤ P) (hQ : 2 ≤ Q) : countSFast P Q = countS P Q := by
  unfold countSFast countS
  have h1 := countSFastAux_eq (P := P) (Q := Q) (by omega) (by omega) (P - 1) 1 Q 0
    le_rfl (by omega) (Or.inr (le_of_lt (hCol_lt_Q (by omega) (by omega) le_rfl)))
  rw [h1, zero_add, show 1 + (P - 1) = P by omega]

def checkPair (P Q : ℕ) : Bool :=
  decide (3927 * (2 * (P + Q)) < 10000 * Q + 3927 * ((Q - P) ^ 2 + 1)) ||
  decide (160000 * countSFast P Q < 31415 * (P + Q - 1) ^ 2)

def checkQRange (P : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    let Q := P + k
    (if P + Q < 115 then checkPair P Q else true) && checkQRange P k

def checkAllSmall : ℕ → Bool
  | 0 => true
  | P + 1 =>
    (if 2 ≤ P + 1 then checkQRange (P + 1) (115 - 2 * (P + 1)) else true) && checkAllSmall P

lemma checkAllSmall_true : checkAllSmall 58 = true := by decide

lemma checkQRange_sound {P k : ℕ} (h : checkQRange P k = true) :
    ∀ Q, P ≤ Q → Q < P + k → P + Q < 115 → checkPair P Q = true := by
  induction k with
  | zero => intro Q _ hlt; omega
  | succ k ih =>
    simp only [checkQRange, Bool.and_eq_true] at h
    intro Q hPQ hQlt hsum
    by_cases heq : Q = P + k
    · subst heq
      have h1 := h.1
      simp only [hsum, ↓reduceIte] at h1
      exact h1
    · exact ih h.2 Q hPQ (by omega) hsum

lemma checkAllSmall_sound {N : ℕ} (h : checkAllSmall N = true) :
    ∀ P Q, 2 ≤ P → P ≤ N → P ≤ Q → P + Q < 115 → checkPair P Q = true := by
  induction N with
  | zero => intro P _ h2 h0; omega
  | succ N ih =>
    simp only [checkAllSmall, Bool.and_eq_true] at h
    intro P Q h2 hPN hPQ hsum
    by_cases heq : P = N + 1
    · subst heq
      have h1 := h.1
      simp only [h2, ↓reduceIte] at h1
      exact checkQRange_sound h1 Q hPQ (by omega) hsum
    · exact ih h.2 P Q h2 (by omega) hPQ hsum

lemma small_pair_bound {P Q : ℕ} (hP : 2 ≤ P) (hPQ : P ≤ Q) (hsum : P + Q < 115)
    (hnot1 : ¬ (3927 * (2 * (P + Q)) < 10000 * Q + 3927 * ((Q - P) ^ 2 + 1))) :
    160000 * countS P Q < 31415 * (P + Q - 1) ^ 2 := by
  have hP58 : P ≤ 58 := by omega
  have hc := checkAllSmall_sound checkAllSmall_true P Q hP hP58 hPQ hsum
  simp only [checkPair, Bool.or_eq_true, decide_eq_true_eq] at hc
  rcases hc with h1 | h2
  · exact absurd h1 hnot1
  · rwa [countSFast_eq hP (le_trans hP hPQ)] at h2

/-! ### Section 2: Exact Floor-Pairing Identity -/

lemma sum_floor_mul_div (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    2 * ∑ k ∈ Finset.Ico 1 a, (k * b) / a = (a - 1) * (b - 1) + (Nat.gcd a b - 1) := by
  have hpair : ∑ k ∈ Finset.Ico 1 a, ((a - k) * b) / a = ∑ k ∈ Finset.Ico 1 a, (k * b) / a := by
    apply Finset.sum_bij (fun k _ => a - k)
    · intro k hk; simp only [Finset.mem_Ico] at hk ⊢; omega
    · intro k₁ hk₁ k₂ hk₂ heq; simp only [Finset.mem_Ico] at hk₁ hk₂; omega
    · intro k hk; simp only [Finset.mem_Ico] at hk
      exact ⟨a - k, by simp only [Finset.mem_Ico]; omega, by omega⟩
    · intro k _; rfl
  have h2sum : 2 * ∑ k ∈ Finset.Ico 1 a, (k * b) / a =
      ∑ k ∈ Finset.Ico 1 a, ((k * b) / a + ((a - k) * b) / a) := by
    rw [two_mul, Finset.sum_add_distrib, hpair]
  rw [h2sum]
  have hterm : ∀ k ∈ Finset.Ico 1 a,
      (k * b) / a + ((a - k) * b) / a = (b - 1) + if a ∣ k * b then 1 else 0 := by
    intro k hk
    simp only [Finset.mem_Ico] at hk
    have hsum_eq : k * b + (a - k) * b = a * b := by
      rw [← add_mul, Nat.add_sub_of_le (le_of_lt hk.2)]
    have hdm1 := Nat.div_add_mod (k * b) a
    have hdm2 := Nat.div_add_mod ((a - k) * b) a
    have hm1 := Nat.mod_lt (k * b) ha
    have hm2 := Nat.mod_lt ((a - k) * b) ha
    by_cases hdvd : a ∣ k * b
    · rw [if_pos hdvd]
      have hr1 : k * b % a = 0 := Nat.mod_eq_zero_of_dvd hdvd
      have hdvd2 : a ∣ (a - k) * b := by
        rcases hdvd with ⟨c, hc⟩
        refine ⟨b - c, ?_⟩
        have hcb : c ≤ b := Nat.le_of_mul_le_mul_left (by omega : a * c ≤ a * b) ha
        rw [Nat.mul_sub_left_distrib]; omega
      have hr2 : (a - k) * b % a = 0 := Nat.mod_eq_zero_of_dvd hdvd2
      have hmul : a * ((k * b) / a + ((a - k) * b) / a) = a * b := by
        rw [mul_add]; linarith
      have hq : (k * b) / a + ((a - k) * b) / a = b := Nat.eq_of_mul_eq_mul_left ha hmul
      omega
    · rw [if_neg hdvd]
      have hr1 : 0 < k * b % a := Nat.pos_of_ne_zero (fun h => hdvd (Nat.dvd_of_mod_eq_zero h))
      have htot : a * ((k * b) / a + ((a - k) * b) / a) + (k * b % a + (a - k) * b % a) = a * b := by
        rw [mul_add]; linarith
      have hle : (k * b) / a + ((a - k) * b) / a ≤ b :=
        Nat.le_of_mul_le_mul_left (by omega : a * ((k * b) / a + ((a - k) * b) / a) ≤ a * b) ha
      have hmod_sum : k * b % a + (a - k) * b % a = a := by
        have hdiv : a ∣ (k * b % a + (a - k) * b % a) := by
          refine ⟨b - ((k * b) / a + ((a - k) * b) / a), ?_⟩
          rw [Nat.mul_sub_left_distrib]; omega
        rcases hdiv with ⟨t, ht⟩
        have ht_ne0 : t ≠ 0 := by intro h0; subst h0; omega
        have ht_lt2 : t < 2 := by
          by_contra hge
          have h2a : 2 * a ≤ a * t := by
            have : 2 ≤ t := by omega
            calc 2 * a = a * 2 := by ring
              _ ≤ a * t := Nat.mul_le_mul_left a this
          omega
        have ht1 : t = 1 := by omega
        subst ht1; omega
      have hmul : a * ((k * b) / a + ((a - k) * b) / a + 1) = a * b := by
        rw [mul_add, mul_add, mul_one]; linarith
      have hq : (k * b) / a + ((a - k) * b) / a + 1 = b := Nat.eq_of_mul_eq_mul_left ha hmul
      omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
  congr 1
  rw [Finset.sum_boole, Nat.cast_id]
  set g := Nat.gcd a b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  set a' := a / g
  set b' := b / g
  have ha_eq : a = g * a' := (Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)).symm
  have hb_eq : b = g * b' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)).symm
  have ha' : 0 < a' := by nlinarith
  have hcop : Nat.Coprime a' b' := Nat.coprime_div_gcd_div_gcd hg
  have hcard : ((Finset.Ico 1 a).filter (fun k => a ∣ k * b)).card = (Finset.Ico 1 g).card := by
    apply Finset.card_bij (fun k _ => k / a')
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Ico] at hk ⊢
      have hdvd_a' : a' ∣ k := by
        have h1 : g * a' ∣ k * (g * b') := by rw [← ha_eq, ← hb_eq]; exact hk.2
        have h2 : g * a' ∣ g * (k * b') := by rwa [mul_left_comm] at h1
        have h3 : a' ∣ k * b' := (mul_dvd_mul_iff_left (Nat.ne_of_gt hg)).mp h2
        exact hcop.dvd_of_dvd_mul_right h3
      rcases hdvd_a' with ⟨t, rfl⟩
      have ht1 : 1 ≤ t := by nlinarith
      have htg : t < g := by nlinarith
      rw [Nat.mul_div_cancel_left t ha']
      exact ⟨ht1, htg⟩
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_filter, Finset.mem_Ico] at hk₁ hk₂
      have h1 : a' ∣ k₁ := by
        have : g * a' ∣ g * (k₁ * b') := by rw [← ha_eq, mul_left_comm, ← hb_eq]; exact hk₁.2
        exact hcop.dvd_of_dvd_mul_right ((mul_dvd_mul_iff_left (Nat.ne_of_gt hg)).mp this)
      have h2 : a' ∣ k₂ := by
        have : g * a' ∣ g * (k₂ * b') := by rw [← ha_eq, mul_left_comm, ← hb_eq]; exact hk₂.2
        exact hcop.dvd_of_dvd_mul_right ((mul_dvd_mul_iff_left (Nat.ne_of_gt hg)).mp this)
      rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
    · intro t ht
      simp only [Finset.mem_Ico] at ht
      refine ⟨a' * t, ?_, Nat.mul_div_cancel_left t ha'⟩
      simp only [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨by nlinarith, by nlinarith⟩, ?_⟩
      refine ⟨t * b', ?_⟩
      rw [ha_eq, hb_eq]; ring
  rw [hcard, Nat.card_Ico]

lemma segment_sum_bound {h : ℕ → ℕ} {x₁ x₂ y₁ y₂ : ℕ}
    (hx : x₁ < x₂) (hy : y₂ < y₁)
    (hmid : ∀ i ∈ Finset.Ico (x₁ + 1) x₂,
      ((h i : ℤ) - (y₁ : ℤ)) * ((x₂ - x₁ : ℕ) : ℤ) ≤
        ((y₂ : ℤ) - (y₁ : ℤ)) * ((i - x₁ : ℕ) : ℤ))
    (hend : h x₂ ≤ y₂) :
    2 * ∑ i ∈ Finset.Ico (x₁ + 1) (x₂ + 1), h i + (x₂ - x₁) + (y₁ - y₂) ≤
      (x₂ - x₁) * (y₁ + y₂) + Nat.gcd (x₂ - x₁) (y₁ - y₂) := by
  set dx := x₂ - x₁
  set dy := y₁ - y₂
  have hdx : 0 < dx := by omega
  have hdy : 0 < dy := by omega
  have hsplit : Finset.Ico (x₁ + 1) (x₂ + 1) = insert x₂ (Finset.Ico (x₁ + 1) x₂) := by
    ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have hpt : ∀ i ∈ Finset.Ico (x₁ + 1) x₂, h i ≤ y₂ + ((x₂ - i) * dy) / dx := by
    intro i hi
    have hm := hmid i hi
    simp only [Finset.mem_Ico] at hi
    have hmul : (h i : ℤ) * (dx : ℤ) ≤ (y₂ : ℤ) * (dx : ℤ) + ((x₂ - i : ℕ) : ℤ) * (dy : ℤ) := by
      have h1 : ((i - x₁ : ℕ) : ℤ) + ((x₂ - i : ℕ) : ℤ) = (dx : ℤ) := by omega
      have h2 : (y₁ : ℤ) = (y₂ : ℤ) + (dy : ℤ) := by omega
      nlinarith
    have hmulN : h i * dx ≤ y₂ * dx + (x₂ - i) * dy := by omega
    have hdiv : h i ≤ (dx * y₂ + (x₂ - i) * dy) / dx := by
      rw [Nat.le_div_iff_mul_le hdx]; linarith
    rwa [Nat.mul_add_div hdx] at hdiv
  have hsum_le : ∑ i ∈ Finset.Ico (x₁ + 1) x₂, h i ≤
      ∑ i ∈ Finset.Ico (x₁ + 1) x₂, (y₂ + ((x₂ - i) * dy) / dx) :=
    Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, smul_eq_mul] at hsum_le
  have hbij : ∑ i ∈ Finset.Ico (x₁ + 1) x₂, ((x₂ - i) * dy) / dx =
      ∑ k ∈ Finset.Ico 1 dx, (k * dy) / dx := by
    apply Finset.sum_bij (fun i _ => x₂ - i)
    · intro i hi; simp only [Finset.mem_Ico] at hi ⊢; omega
    · intro i₁ hi₁ i₂ hi₂ heq; simp only [Finset.mem_Ico] at hi₁ hi₂; omega
    · intro k hk; simp only [Finset.mem_Ico] at hk
      exact ⟨x₂ - k, by simp only [Finset.mem_Ico]; omega, by omega⟩
    · intro i _; rfl
  rw [hbij] at hsum_le
  have hfl := sum_floor_mul_div dx dy hdx hdy
  have hlen : x₂ - (x₁ + 1) = dx - 1 := by omega
  rw [hlen] at hsum_le
  have hge1 : 1 ≤ Nat.gcd dx dy := Nat.gcd_pos_of_pos_left dy hdx
  have h_id : 2 * y₂ + 2 * ((dx - 1) * y₂) + ((dx - 1) * (dy - 1) + (Nat.gcd dx dy - 1)) + dx + dy =
      dx * (y₁ + y₂) + Nat.gcd dx dy := by
    zify [hge1, show 1 ≤ dx by omega, show 1 ≤ dy by omega]
    have : (dy : ℤ) = (y₁ : ℤ) - (y₂ : ℤ) := by omega
    nlinarith
  omega

/-! ### Section 3: Greedy Max-Slope Upper Concave Lattice Chain -/

/-- Pick `x' ∈ (x, P]` maximizing slope `(h x' - h x) / (x' - x)`, breaking ties by largest `x'`. -/
def bestNextAux (h : ℕ → ℕ) (x : ℕ) : ℕ → ℕ → ℕ
  | 0, best => best
  | k + 1, best =>
    let cand := x + k + 1
    let best' :=
      if ((h best : ℤ) - (h x : ℤ)) * ((cand - x : ℕ) : ℤ) <
          ((h cand : ℤ) - (h x : ℤ)) * ((best - x : ℕ) : ℤ)
        ∨ (((h best : ℤ) - (h x : ℤ)) * ((cand - x : ℕ) : ℤ) =
            ((h cand : ℤ) - (h x : ℤ)) * ((best - x : ℕ) : ℤ) ∧ best < cand)
      then cand else best
    bestNextAux h x k best'

lemma bestNextAux_spec (h : ℕ → ℕ) (x : ℕ) :
    ∀ k best, x < best →
      let r := bestNextAux h x k best
      x < r ∧
      (r = best ∨ r ≤ x + k) ∧
      ((h best : ℤ) - (h x : ℤ)) * ((r - x : ℕ) : ℤ) ≤
        ((h r : ℤ) - (h x : ℤ)) * ((best - x : ℕ) : ℤ) ∧
      (r < best → ((h best : ℤ) - (h x : ℤ)) * ((r - x : ℕ) : ℤ) <
        ((h r : ℤ) - (h x : ℤ)) * ((best - x : ℕ) : ℤ)) ∧
      (∀ z, x < z → z ≤ x + k →
        ((h z : ℤ) - (h x : ℤ)) * ((r - x : ℕ) : ℤ) ≤
          ((h r : ℤ) - (h x : ℤ)) * ((z - x : ℕ) : ℤ)) ∧
      (∀ z, r < z → z ≤ x + k →
        ((h z : ℤ) - (h x : ℤ)) * ((r - x : ℕ) : ℤ) <
          ((h r : ℤ) - (h x : ℤ)) * ((z - x : ℕ) : ℤ)) := by
  intro k
  induction k with
  | zero =>
    intro best hb
    dsimp only [bestNextAux]
    refine ⟨hb, Or.inl rfl, le_rfl, fun hlt => by omega,
      fun z h1 h2 => by omega, fun z h1 h2 => by omega⟩
  | succ k ih =>
    intro best hb
    dsimp only [bestNextAux]
    set cand := x + k + 1
    have hcand : x < cand := by omega
    by_cases hcond : ((h best : ℤ) - (h x : ℤ)) * ((cand - x : ℕ) : ℤ) <
          ((h cand : ℤ) - (h x : ℤ)) * ((best - x : ℕ) : ℤ)
        ∨ (((h best : ℤ) - (h x : ℤ)) * ((cand - x : ℕ) : ℤ) =
            ((h cand : ℤ) - (h x : ℤ)) * ((best - x : ℕ) : ℤ) ∧ best < cand)
    · rw [if_pos hcond]
      obtain ⟨hr1, hr2, hr3, hr5, hr6, hr7⟩ := ih cand hcand
      set r := bestNextAux h x k cand
      have hrx : (0 : ℤ) < ((r - x : ℕ) : ℤ) := by omega
      have hcx : (0 : ℤ) < ((cand - x : ℕ) : ℤ) := by omega
      have hbx : (0 : ℤ) < ((best - x : ℕ) : ℤ) := by omega
      have hbc : ((h best : ℤ) - (h x : ℤ)) * ((cand - x : ℕ) : ℤ) ≤
          ((h cand : ℤ) - (h x : ℤ)) * ((best - x : ℕ) : ℤ) := by
        rcases hcond with hlt | ⟨heq, _⟩ <;> linarith
      have hbr : ((h best : ℤ) - (h x : ℤ)) * ((r - x : ℕ) : ℤ) ≤
          ((h r : ℤ) - (h x : ℤ)) * ((best - x : ℕ) : ℤ) := by
        nlinarith
      refine ⟨hr1, Or.inr (by rcases hr2 with heq | hle <;> omega), hbr, ?_, ?_, ?_⟩
      · intro hrb
        rcases hcond with hlt | ⟨heq, hbc_lt⟩
        · nlinarith
        · have hrc : r < cand := by omega
          have hlt2 := hr5 hrc
          nlinarith
      · intro z hz1 hz2
        by_cases hzc : z = cand
        · rw [hzc]; exact hr3
        · exact hr6 z hz1 (by omega)
      · intro z hzr hz2
        by_cases hzc : z = cand
        · rw [hzc]; exact hr5 (by omega)
        · exact hr7 z hzr (by omega)
    · rw [if_neg hcond]
      obtain ⟨hr1, hr2, hr3, hr5, hr6, hr7⟩ := ih best hb
      set r := bestNextAux h x k best
      have hrx : (0 : ℤ) < ((r - x : ℕ) : ℤ) := by omega
      have hcx : (0 : ℤ) < ((cand - x : ℕ) : ℤ) := by omega
      have hbx : (0 : ℤ) < ((best - x : ℕ) : ℤ) := by omega
      have hcb_le : ((h cand : ℤ) - (h x : ℤ)) * ((best - x : ℕ) : ℤ) ≤
          ((h best : ℤ) - (h x : ℤ)) * ((cand - x : ℕ) : ℤ) := by
        push Not at hcond; exact hcond.1
      have hcr : ((h cand : ℤ) - (h x : ℤ)) * ((r - x : ℕ) : ℤ) ≤
          ((h r : ℤ) - (h x : ℤ)) * ((cand - x : ℕ) : ℤ) := by
        nlinarith
      refine ⟨hr1, ?_, hr3, hr5, ?_, ?_⟩
      · rcases hr2 with heq | hle
        · exact Or.inl heq
        · exact Or.inr (by omega)
      · intro z hz1 hz2
        by_cases hzc : z = cand
        · rw [hzc]; exact hcr
        · exact hr6 z hz1 (by omega)
      · intro z hzr hz2
        by_cases hzc : z = cand
        · rw [hzc]
          push Not at hcond
          by_cases hlt : ((h cand : ℤ) - (h x : ℤ)) * ((best - x : ℕ) : ℤ) <
              ((h best : ℤ) - (h x : ℤ)) * ((cand - x : ℕ) : ℤ)
          · nlinarith
          · have heq : ((h best : ℤ) - (h x : ℤ)) * ((cand - x : ℕ) : ℤ) =
                ((h cand : ℤ) - (h x : ℤ)) * ((best - x : ℕ) : ℤ) := by linarith
            have hcb : cand ≤ best := hcond.2 heq
            have hrb : r < best := by omega
            have hlt2 := hr5 hrb
            nlinarith
        · exact hr7 z hzr (by omega)

def nextX (h : ℕ → ℕ) (P x : ℕ) : ℕ :=
  bestNextAux h x (P - x) P

lemma nextX_spec (h : ℕ → ℕ) {P x : ℕ} (hxP : x < P) :
    x < nextX h P x ∧ nextX h P x ≤ P ∧
    (∀ z, x < z → z ≤ P →
      ((h z : ℤ) - (h x : ℤ)) * ((nextX h P x - x : ℕ) : ℤ) ≤
        ((h (nextX h P x) : ℤ) - (h x : ℤ)) * ((z - x : ℕ) : ℤ)) ∧
    (∀ z, nextX h P x < z → z ≤ P →
      ((h z : ℤ) - (h x : ℤ)) * ((nextX h P x - x : ℕ) : ℤ) <
        ((h (nextX h P x) : ℤ) - (h x : ℤ)) * ((z - x : ℕ) : ℤ)) := by
  obtain ⟨h1, h2, _, _, h6, h7⟩ := bestNextAux_spec h x (P - x) P hxP
  have hadd : x + (P - x) = P := by omega
  rw [hadd] at h2 h6 h7
  dsimp only [nextX]
  refine ⟨h1, ?_, h6, h7⟩
  rcases h2 with heq | hle <;> omega

structure ChainEdge (h : ℕ → ℕ) (P : ℕ) where
  x₁ : ℕ
  x₂ : ℕ
  hx : x₁ < x₂
  hxP : x₂ ≤ P
  hy : h x₂ < h x₁
  hmax : ∀ z, x₁ < z → z ≤ P →
    ((h z : ℤ) - (h x₁ : ℤ)) * ((x₂ - x₁ : ℕ) : ℤ) ≤
      ((h x₂ : ℤ) - (h x₁ : ℤ)) * ((z - x₁ : ℕ) : ℤ)
  hstrict : ∀ z, x₂ < z → z ≤ P →
    ((h z : ℤ) - (h x₁ : ℤ)) * ((x₂ - x₁ : ℕ) : ℤ) <
      ((h x₂ : ℤ) - (h x₁ : ℤ)) * ((z - x₁ : ℕ) : ℤ)

/-- Fast isolated cross-multiplication helpers to avoid `nlinarith` blowups. -/
lemma slope_lt_helper {dy0 dx0 dy1 dx1 dy2 dx2 : ℤ}
    (hdx0 : 0 < dx0) (hdx1 : 0 < dx1) (hdx2 : 0 < dx2)
    (h1 : dy0 * dx2 < dy2 * dx0) (h2 : dx1 * dy2 ≤ dy1 * dx2) :
    dy0 * dx1 < dy1 * dx0 := by
  have ha : dy0 * dx1 * dx2 < dy2 * dx0 * dx1 := by nlinarith
  have hb : dy2 * dx0 * dx1 ≤ dy1 * dx0 * dx2 := by nlinarith
  nlinarith

lemma slope_le_helper {dy0 dx0 dy1 dx1 dy2 dx2 : ℤ}
    (hdx0 : 0 < dx0) (hdx1 : 0 < dx1) (hdx2 : 0 ≤ dx2)
    (h1 : dy2 * dx0 ≤ dy0 * dx2) (h2 : dy0 * dx1 < dy1 * dx0) :
    dy2 * dx1 ≤ dy1 * dx2 := by
  have ha : dy2 * dx1 * dx0 ≤ dy0 * dx1 * dx2 := by nlinarith
  have hb : dy0 * dx1 * dx2 ≤ dy1 * dx2 * dx0 := by nlinarith
  nlinarith

def buildEdges (h : ℕ → ℕ) (P : ℕ) : ∀ (fuel x : ℕ),
    x ≤ P → P - x ≤ fuel →
    (∀ z, x < z → z ≤ P → h z < h x) →
    List (ChainEdge h P)
  | 0, _, _, _, _ => []
  | fuel + 1, x, hxP, hfuel, hneg =>
    if hlt : x < P then
      let x' := nextX h P x
      let hsp := nextX_spec h hlt
      let e : ChainEdge h P :=
        { x₁ := x
          x₂ := x'
          hx := hsp.1
          hxP := hsp.2.1
          hy := hneg x' hsp.1 hsp.2.1
          hmax := hsp.2.2.1
          hstrict := hsp.2.2.2 }
      have hneg' : ∀ z, x' < z → z ≤ P → h z < h x' := by
        intro z hz1 hz2
        have hst := hsp.2.2.2 z hz1 hz2
        have hhy : h x' < h x := hneg x' hsp.1 hsp.2.1
        have h1 : ((z - x : ℕ) : ℤ) = ((x' - x : ℕ) : ℤ) + ((z - x' : ℕ) : ℤ) := by omega
        have h2 : ((h z : ℤ) - (h x' : ℤ)) * ((x' - x : ℕ) : ℤ) <
            ((h x' : ℤ) - (h x : ℤ)) * ((z - x' : ℕ) : ℤ) := by nlinarith
        have h3 : ((h x' : ℤ) - (h x : ℤ)) * ((z - x' : ℕ) : ℤ) < 0 := by
          have : (h x' : ℤ) - (h x : ℤ) < 0 := by omega
          have : (0 : ℤ) < ((z - x' : ℕ) : ℤ) := by omega
          nlinarith
        have : (0 : ℤ) < ((x' - x : ℕ) : ℤ) := by omega
        have : (h z : ℤ) - (h x' : ℤ) < 0 := by nlinarith
        omega
      e :: buildEdges h P fuel x' hsp.2.1 (by omega) hneg'
    else []

lemma buildEdges_props (h : ℕ → ℕ) (P : ℕ) :
    ∀ (fuel x : ℕ) (hxP : x ≤ P) (hfuel : P - x ≤ fuel)
      (hneg : ∀ z, x < z → z ≤ P → h z < h x),
      let es := buildEdges h P fuel x hxP hfuel hneg
      (∑ i ∈ Finset.Ico (x + 1) (P + 1), h i =
        (es.map (fun e => ∑ i ∈ Finset.Ico (e.x₁ + 1) (e.x₂ + 1), h i)).sum) ∧
      ((es.map (fun e => e.x₂ - e.x₁)).sum = P - x) ∧
      ((es.map (fun e => h e.x₁ - h e.x₂)).sum = h x - h P) ∧
      (es.Pairwise (fun e₁ e₂ =>
        e₁.x₂ ≤ e₂.x₁ ∧
        (h e₁.x₁ - h e₁.x₂) * (e₂.x₂ - e₂.x₁) < (h e₂.x₁ - h e₂.x₂) * (e₁.x₂ - e₁.x₁))) ∧
      (∀ e ∈ es, x ≤ e.x₁) ∧
      (∀ e ∈ es, ∀ z, x ≤ z → z ≤ P →
        (h e.x₁ - h e.x₂) * z + (e.x₂ - e.x₁) * h z ≤
          (h e.x₁ - h e.x₂) * e.x₁ + (e.x₂ - e.x₁) * h e.x₁) := by
  intro fuel
  induction fuel with
  | zero =>
    intro x hxP hfuel hneg
    have hxeq : x = P := by omega
    subst hxeq
    simp [buildEdges]
  | succ fuel ih =>
    intro x hxP hfuel hneg
    by_cases hlt : x < P
    · simp only [buildEdges, hlt, ↓reduceDIte]
      set x' := nextX h P x
      have hsp := nextX_spec h hlt
      have hneg' : ∀ z, x' < z → z ≤ P → h z < h x' := by
        intro z hz1 hz2
        have hst := hsp.2.2.2 z hz1 hz2
        have hhy : h x' < h x := hneg x' hsp.1 hsp.2.1
        have h1 : ((z - x : ℕ) : ℤ) = ((x' - x : ℕ) : ℤ) + ((z - x' : ℕ) : ℤ) := by omega
        have : (0 : ℤ) < ((x' - x : ℕ) : ℤ) := by omega
        have : (0 : ℤ) < ((z - x' : ℕ) : ℤ) := by omega
        have : (h z : ℤ) < (h x' : ℤ) := by nlinarith
        omega
      set e0 : ChainEdge h P :=
        { x₁ := x, x₂ := x', hx := hsp.1, hxP := hsp.2.1, hy := hneg x' hsp.1 hsp.2.1,
          hmax := hsp.2.2.1, hstrict := hsp.2.2.2 }
      have he01 : e0.x₁ = x := rfl
      have he02 : e0.x₂ = x' := rfl
      obtain ⟨ih_sum, ih_dx, ih_dy, ih_pw, ih_xge, ih_sup⟩ :=
        ih x' hsp.2.1 (by omega) hneg'
      set rest := buildEdges h P fuel x' hsp.2.1 (by omega) hneg'
      have hhy0 : h x' < h x := e0.hy
      have hhyP : h P ≤ h x' := by
        by_cases h' : x' < P
        · exact le_of_lt (hneg' P h' le_rfl)
        · rw [show x' = P by omega]
      have hslope_e0 : ∀ e ∈ rest,
          e0.x₂ ≤ e.x₁ ∧
          (h e0.x₁ - h e0.x₂) * (e.x₂ - e.x₁) < (h e.x₁ - h e.x₂) * (e0.x₂ - e0.x₁) := by
        intro e he
        have hxge := ih_xge e he
        refine ⟨hxge, ?_⟩
        rw [he01, he02]
        have he2_gt : x' < e.x₂ := lt_of_le_of_lt hxge e.hx
        have hst2 := e0.hstrict e.x₂ he2_gt e.hxP
        rw [he01, he02] at hst2
        have h1 : ((e.x₂ - x : ℕ) : ℤ) = ((x' - x : ℕ) : ℤ) + ((e.x₂ - x' : ℕ) : ℤ) := by omega
        have hlt_x' : ((h x : ℤ) - (h x' : ℤ)) * ((e.x₂ - x' : ℕ) : ℤ) <
            ((h x' : ℤ) - (h e.x₂ : ℤ)) * ((x' - x : ℕ) : ℤ) := by linarith [
              show ((h e.x₂ : ℤ) - (h x : ℤ)) * ((x' - x : ℕ) : ℤ) -
                  ((h x' : ℤ) - (h x : ℤ)) * ((e.x₂ - x : ℕ) : ℤ) =
                  ((h x : ℤ) - (h x' : ℤ)) * ((e.x₂ - x' : ℕ) : ℤ) -
                  ((h x' : ℤ) - (h e.x₂ : ℤ)) * ((x' - x : ℕ) : ℤ) by rw [h1]; ring]
        have hsup_x' := ih_sup e he x' le_rfl hsp.2.1
        have hsup_Z : ((e.x₂ - e.x₁ : ℕ) : ℤ) * ((h x' : ℤ) - (h e.x₂ : ℤ)) ≤
            ((h e.x₁ - h e.x₂ : ℕ) : ℤ) * ((e.x₂ - x' : ℕ) : ℤ) := by
          have he12 : ((h e.x₁ - h e.x₂ : ℕ) : ℤ) = (h e.x₁ : ℤ) - (h e.x₂ : ℤ) := by
            have := e.hy; omega
          have hx12 : ((e.x₂ - e.x₁ : ℕ) : ℤ) = (e.x₂ : ℤ) - (e.x₁ : ℤ) := by
            have := e.hx; omega
          have hxx' : ((e.x₂ - x' : ℕ) : ℤ) = (e.x₂ : ℤ) - (x' : ℤ) := by omega
          have hsup_I : ((h e.x₁ - h e.x₂ : ℕ) : ℤ) * (x' : ℤ) +
              ((e.x₂ - e.x₁ : ℕ) : ℤ) * (h x' : ℤ) ≤
              ((h e.x₁ - h e.x₂ : ℕ) : ℤ) * (e.x₁ : ℤ) +
              ((e.x₂ - e.x₁ : ℕ) : ℤ) * (h e.x₁ : ℤ) := by exact_mod_cast hsup_x'
          have hident : ((e.x₂ - e.x₁ : ℕ) : ℤ) * ((h x' : ℤ) - (h e.x₂ : ℤ)) -
              ((h e.x₁ - h e.x₂ : ℕ) : ℤ) * ((e.x₂ - x' : ℕ) : ℤ) =
              (((h e.x₁ - h e.x₂ : ℕ) : ℤ) * (x' : ℤ) + ((e.x₂ - e.x₁ : ℕ) : ℤ) * (h x' : ℤ)) -
              (((h e.x₁ - h e.x₂ : ℕ) : ℤ) * (e.x₁ : ℤ) + ((e.x₂ - e.x₁ : ℕ) : ℤ) * (h e.x₁ : ℤ)) := by
            rw [he12, hx12, hxx']; ring
          linarith
        have hfinal := slope_lt_helper
          (by omega : (0 : ℤ) < ((x' - x : ℕ) : ℤ))
          (by have := e.hx; omega : (0 : ℤ) < ((e.x₂ - e.x₁ : ℕ) : ℤ))
          (by omega : (0 : ℤ) < ((e.x₂ - x' : ℕ) : ℤ))
          hlt_x' hsup_Z
        have hdy0 : ((h x - h x' : ℕ) : ℤ) = (h x : ℤ) - (h x' : ℤ) := by omega
        have hltZ : ((h x - h x' : ℕ) : ℤ) * ((e.x₂ - e.x₁ : ℕ) : ℤ) <
            ((h e.x₁ - h e.x₂ : ℕ) : ℤ) * ((x' - x : ℕ) : ℤ) := by
          rw [hdy0]; exact hfinal
        exact_mod_cast hltZ
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [List.map_cons, List.sum_cons, ← ih_sum, he01, he02]
        rw [← Finset.sum_Ico_consecutive h (by omega : x + 1 ≤ x' + 1) (by omega : x' + 1 ≤ P + 1)]
      · simp only [List.map_cons, List.sum_cons, ih_dx, he01, he02]; omega
      · simp only [List.map_cons, List.sum_cons, ih_dy, he01, he02]; omega
      · exact List.pairwise_cons.mpr ⟨hslope_e0, ih_pw⟩
      · intro e he
        rcases List.mem_cons.mp he with rfl | he'
        · exact le_rfl
        · exact le_trans (le_of_lt hsp.1) (ih_xge e he')
      · intro e he z hz1 hz2
        rcases List.mem_cons.mp he with rfl | he'
        · rw [he01, he02]
          by_cases hzx : z = x
          · subst hzx; exact le_rfl
          · have hm := e0.hmax z (by omega) hz2
            rw [he01, he02] at hm
            have hdy0 : ((h x - h x' : ℕ) : ℤ) = (h x : ℤ) - (h x' : ℤ) := by omega
            have hzx_eq : ((z - x : ℕ) : ℤ) = (z : ℤ) - (x : ℤ) := by omega
            have hgoalZ : ((h x - h x' : ℕ) : ℤ) * (z : ℤ) +
                ((x' - x : ℕ) : ℤ) * (h z : ℤ) ≤
                ((h x - h x' : ℕ) : ℤ) * (x : ℤ) +
                ((x' - x : ℕ) : ℤ) * (h x : ℤ) := by
              have hident : (((h x - h x' : ℕ) : ℤ) * (z : ℤ) +
                    ((x' - x : ℕ) : ℤ) * (h z : ℤ)) -
                  (((h x - h x' : ℕ) : ℤ) * (x : ℤ) +
                    ((x' - x : ℕ) : ℤ) * (h x : ℤ)) =
                  ((h z : ℤ) - (h x : ℤ)) * ((x' - x : ℕ) : ℤ) -
                  ((h x' : ℤ) - (h x : ℤ)) * ((z - x : ℕ) : ℤ) := by
                rw [hdy0, hzx_eq]; ring
              linarith
            exact_mod_cast hgoalZ
        · by_cases hzx' : x' ≤ z
          · exact ih_sup e he' z hzx' hz2
          · have hsup_x' := ih_sup e he' x' le_rfl hsp.2.1
            have hsl := (hslope_e0 e he').2
            rw [he01, he02] at hsl
            have hle_e0 : ((h z : ℤ) - (h x' : ℤ)) * ((x' - x : ℕ) : ℤ) ≤
                ((h x : ℤ) - (h x' : ℤ)) * ((x' - z : ℕ) : ℤ) := by
              by_cases hzx : z = x
              · subst hzx; exact le_rfl
              · have hm := e0.hmax z (by omega) hz2
                rw [he01, he02] at hm
                have h1 : ((z - x : ℕ) : ℤ) + ((x' - z : ℕ) : ℤ) = ((x' - x : ℕ) : ℤ) := by omega
                have hident : ((h z : ℤ) - (h x' : ℤ)) * ((x' - x : ℕ) : ℤ) -
                    ((h x : ℤ) - (h x' : ℤ)) * ((x' - z : ℕ) : ℤ) =
                    ((h z : ℤ) - (h x : ℤ)) * ((x' - x : ℕ) : ℤ) -
                    ((h x' : ℤ) - (h x : ℤ)) * ((z - x : ℕ) : ℤ) := by
                  have : ((z - x : ℕ) : ℤ) = ((x' - x : ℕ) : ℤ) - ((x' - z : ℕ) : ℤ) := by linarith
                  rw [this]; ring
                linarith
            have hslZ : ((h x : ℤ) - (h x' : ℤ)) * ((e.x₂ - e.x₁ : ℕ) : ℤ) <
                ((h e.x₁ - h e.x₂ : ℕ) : ℤ) * ((x' - x : ℕ) : ℤ) := by
              have hdy0 : ((h x - h x' : ℕ) : ℤ) = (h x : ℤ) - (h x' : ℤ) := by omega
              have hN : ((h x - h x' : ℕ) : ℤ) * ((e.x₂ - e.x₁ : ℕ) : ℤ) <
                  ((h e.x₁ - h e.x₂ : ℕ) : ℤ) * ((x' - x : ℕ) : ℤ) := by
                exact_mod_cast hsl
              rw [hdy0] at hN; exact hN
            have hstep := slope_le_helper
              (by omega : (0 : ℤ) < ((x' - x : ℕ) : ℤ))
              (by have := e.hx; omega : (0 : ℤ) < ((e.x₂ - e.x₁ : ℕ) : ℤ))
              (by omega : (0 : ℤ) ≤ ((x' - z : ℕ) : ℤ))
              hle_e0 hslZ
            have hsupI : ((h e.x₁ - h e.x₂ : ℕ) : ℤ) * (x' : ℤ) +
                ((e.x₂ - e.x₁ : ℕ) : ℤ) * (h x' : ℤ) ≤
                ((h e.x₁ - h e.x₂ : ℕ) : ℤ) * (e.x₁ : ℤ) +
                ((e.x₂ - e.x₁ : ℕ) : ℤ) * (h e.x₁ : ℤ) := by exact_mod_cast hsup_x'
            have hxz : ((x' - z : ℕ) : ℤ) = (x' : ℤ) - (z : ℤ) := by omega
            have hgoalZ : ((h e.x₁ - h e.x₂ : ℕ) : ℤ) * (z : ℤ) +
                ((e.x₂ - e.x₁ : ℕ) : ℤ) * (h z : ℤ) ≤
                ((h e.x₁ - h e.x₂ : ℕ) : ℤ) * (e.x₁ : ℤ) +
                ((e.x₂ - e.x₁ : ℕ) : ℤ) * (h e.x₁ : ℤ) := by
              rw [hxz] at hstep
              linarith
            exact_mod_cast hgoalZ
    · have hxeq : x = P := by omega
      subst hxeq
      simp [buildEdges]

/-! ### Section 4: Radial `arctan` Cap Bound and `h_r ≥ 1 - 1/P - 1/Q` -/

lemma arctan_cap_bound {h sa sb : ℝ} (hh : 0 < h) (hs : sa ≤ sb)
    (ha : h ^ 2 + sa ^ 2 ≤ 1) (hb : h ^ 2 + sb ^ 2 ≤ 1) :
    (1 / 12 : ℝ) * h * (sb - sa) ^ 3 ≤
      (1 / 2 : ℝ) * (Real.arctan (sb / h) - Real.arctan (sa / h) - h * (sb - sa)) := by
  let g : ℝ → ℝ := fun s =>
    Real.arctan (s / h) - h * s - h * ((1 - h ^ 2) * s - s ^ 3 / 3)
  have hderiv : ∀ s : ℝ, HasDerivAt g (h * (1 - h ^ 2 - s ^ 2) ^ 2 / (h ^ 2 + s ^ 2)) s := by
    intro s
    have h1 : HasDerivAt (fun t : ℝ => t / h) (1 / h) s := (hasDerivAt_id s).div_const h
    have h2 : HasDerivAt (fun t : ℝ => Real.arctan (t / h)) (1 / (1 + (s / h) ^ 2) * (1 / h)) s := by
      have hc := (Real.hasDerivAt_arctan (s / h)).comp s h1
      exact hc
    have h3 : HasDerivAt (fun t : ℝ => h * t) h s := by
      simpa using (hasDerivAt_id s).const_mul h
    have h4 : HasDerivAt (fun t : ℝ => (1 - h ^ 2) * t - t ^ 3 / 3) ((1 - h ^ 2) - s ^ 2) s := by
      have ha' : HasDerivAt (fun t : ℝ => (1 - h ^ 2) * t) (1 - h ^ 2) s := by
        simpa using (hasDerivAt_id s).const_mul (1 - h ^ 2)
      have hb' : HasDerivAt (fun t : ℝ => t ^ 3 / 3) (s ^ 2) s := by
        have hp := (hasDerivAt_pow 3 s).div_const (3 : ℝ)
        have heq : ((3 : ℕ) : ℝ) * s ^ (3 - 1) / 3 = s ^ 2 := by norm_num
        rwa [heq] at hp
      exact ha'.sub hb'
    have h5 : HasDerivAt (fun t : ℝ => h * ((1 - h ^ 2) * t - t ^ 3 / 3))
        (h * ((1 - h ^ 2) - s ^ 2)) s := h4.const_mul h
    have htot := (h2.sub h3).sub h5
    have hne1 : h ≠ 0 := ne_of_gt hh
    have hne2 : h ^ 2 + s ^ 2 ≠ 0 := by positivity
    have heq : 1 / (1 + (s / h) ^ 2) * (1 / h) - h - h * (1 - h ^ 2 - s ^ 2) =
        h * (1 - h ^ 2 - s ^ 2) ^ 2 / (h ^ 2 + s ^ 2) := by
      rw [div_pow]
      field_simp [hne1, hne2]
      ring
    rwa [heq] at htot
  have hmono : Monotone g := by
    apply monotone_of_deriv_nonneg (fun s => (hderiv s).differentiableAt)
    intro s
    rw [(hderiv s).deriv]
    positivity
  have hle : g sa ≤ g sb := hmono hs
  have h1 : h ^ 2 + (sa ^ 2 + sb ^ 2) / 2 ≤ 1 := by linarith
  have h2 : (sb - sa) * ((1 - h ^ 2) - (sa ^ 2 + sa * sb + sb ^ 2) / 3) ≥ (sb - sa) ^ 3 / 6 := by
    have hdiff : (1 - h ^ 2) - (sa ^ 2 + sa * sb + sb ^ 2) / 3 ≥ (sb - sa) ^ 2 / 6 := by nlinarith
    have hnonneg : 0 ≤ sb - sa := by linarith
    nlinarith
  have hval : g sb - g sa =
      Real.arctan (sb / h) - Real.arctan (sa / h) - h * (sb - sa) -
        h * ((sb - sa) * ((1 - h ^ 2) - (sa ^ 2 + sa * sb + sb ^ 2) / 3)) := by
    dsimp only [g]; ring
  nlinarith

noncomputable def ang (p q : ℝ) : ℝ :=
  Real.arcsin (p / Real.sqrt (p ^ 2 + q ^ 2))

lemma ang_zero_one : ang 0 1 = 0 := by simp [ang]

lemma ang_one_zero : ang 1 0 = Real.pi / 2 := by simp [ang]

lemma le_of_sq_le_sq_nonneg {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  nlinarith

lemma edge_radial_cap {pa qa pb qb : ℝ}
    (hpa : 0 ≤ pa) (hqa : 0 ≤ qa) (hpb : 0 ≤ pb) (hqb : 0 ≤ qb)
    (hp : pa < pb) (hq : qb < qa)
    (ha1 : pa ^ 2 + qa ^ 2 ≤ 1) (hb1 : pb ^ 2 + qb ^ 2 ≤ 1) :
    let d := Real.sqrt ((pb - pa) ^ 2 + (qa - qb) ^ 2)
    let h := (pb * qa - pa * qb) / d
    (1 / 12 : ℝ) * h * d ^ 3 ≤
      (1 / 2 : ℝ) * (ang pb qb - ang pa qa - (pb * qa - pa * qb)) := by
  intro d h
  have hd_pos : 0 < d := Real.sqrt_pos.mpr (by nlinarith)
  have hdet_pos : 0 < pb * qa - pa * qb := by nlinarith
  have hh_pos : 0 < h := div_pos hdet_pos hd_pos
  have hd2 : d ^ 2 = (pb - pa) ^ 2 + (qa - qb) ^ 2 := Real.sq_sqrt (by positivity)
  set dp := pb - pa
  set dq := qa - qb
  set sa := (dp * pa - dq * qa) / d
  set sb := (dp * pb - dq * qb) / d
  have hsb_sa : sb - sa = d := by
    dsimp only [sa, sb, dp, dq]
    field_simp [ne_of_gt hd_pos]
    linarith [hd2]
  have hra_pos : 0 < Real.sqrt (pa ^ 2 + qa ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hrb_pos : 0 < Real.sqrt (pb ^ 2 + qb ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hhsa : h ^ 2 + sa ^ 2 = pa ^ 2 + qa ^ 2 := by
    dsimp only [h, sa, dp, dq]
    field_simp [ne_of_gt hd_pos]
    nlinarith [hd2]
  have hhsb : h ^ 2 + sb ^ 2 = pb ^ 2 + qb ^ 2 := by
    dsimp only [h, sb, dp, dq]
    field_simp [ne_of_gt hd_pos]
    nlinarith [hd2]
  have hcap := arctan_cap_bound hh_pos (by linarith : sa ≤ sb) (by linarith) (by linarith)
  rw [hsb_sa] at hcap
  have hhd : h * d = pb * qa - pa * qb := div_mul_cancel₀ _ (ne_of_gt hd_pos)
  rw [hhd] at hcap
  have hang_eq : ang pb qb - ang pa qa = Real.arctan (sb / h) - Real.arctan (sa / h) := by
    set θ₁ := ang pb qb - ang pa qa
    set θ₂ := Real.arctan (sb / h) - Real.arctan (sa / h)
    have hra2 : (Real.sqrt (pa ^ 2 + qa ^ 2)) ^ 2 = pa ^ 2 + qa ^ 2 := Real.sq_sqrt (by positivity)
    have hrb2 : (Real.sqrt (pb ^ 2 + qb ^ 2)) ^ 2 = pb ^ 2 + qb ^ 2 := Real.sq_sqrt (by positivity)
    have hpa_le : pa / Real.sqrt (pa ^ 2 + qa ^ 2) ≤ 1 := by
      rw [div_le_one hra_pos]
      calc pa = Real.sqrt (pa ^ 2) := (Real.sqrt_sq hpa).symm
        _ ≤ Real.sqrt (pa ^ 2 + qa ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    have hpb_le : pb / Real.sqrt (pb ^ 2 + qb ^ 2) ≤ 1 := by
      rw [div_le_one hrb_pos]
      calc pb = Real.sqrt (pb ^ 2) := (Real.sqrt_sq hpb).symm
        _ ≤ Real.sqrt (pb ^ 2 + qb ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    have hpa_nn : 0 ≤ pa / Real.sqrt (pa ^ 2 + qa ^ 2) := div_nonneg hpa (le_of_lt hra_pos)
    have hpb_nn : 0 ≤ pb / Real.sqrt (pb ^ 2 + qb ^ 2) := div_nonneg hpb (le_of_lt hrb_pos)
    have hsin_a : Real.sin (ang pa qa) = pa / Real.sqrt (pa ^ 2 + qa ^ 2) :=
      Real.sin_arcsin (by linarith) hpa_le
    have hsin_b : Real.sin (ang pb qb) = pb / Real.sqrt (pb ^ 2 + qb ^ 2) :=
      Real.sin_arcsin (by linarith) hpb_le
    have hcos_a : Real.cos (ang pa qa) = qa / Real.sqrt (pa ^ 2 + qa ^ 2) := by
      rw [ang, Real.cos_arcsin]
      have h1 : 1 - (pa / Real.sqrt (pa ^ 2 + qa ^ 2)) ^ 2 = (qa / Real.sqrt (pa ^ 2 + qa ^ 2)) ^ 2 := by
        field_simp [ne_of_gt hra_pos]; linarith [hra2]
      rw [h1, Real.sqrt_sq (div_nonneg hqa (le_of_lt hra_pos))]
    have hcos_b : Real.cos (ang pb qb) = qb / Real.sqrt (pb ^ 2 + qb ^ 2) := by
      rw [ang, Real.cos_arcsin]
      have h1 : 1 - (pb / Real.sqrt (pb ^ 2 + qb ^ 2)) ^ 2 = (qb / Real.sqrt (pb ^ 2 + qb ^ 2)) ^ 2 := by
        field_simp [ne_of_gt hrb_pos]; linarith [hrb2]
      rw [h1, Real.sqrt_sq (div_nonneg hqb (le_of_lt hrb_pos))]
    have hsq_a : Real.sqrt (1 + (sa / h) ^ 2) = Real.sqrt (pa ^ 2 + qa ^ 2) / h := by
      have h1 : 1 + (sa / h) ^ 2 = (Real.sqrt (pa ^ 2 + qa ^ 2) / h) ^ 2 := by
        field_simp [ne_of_gt hh_pos]; linarith [hhsa, hra2]
      rw [h1, Real.sqrt_sq (div_nonneg (le_of_lt hra_pos) (le_of_lt hh_pos))]
    have hsq_b : Real.sqrt (1 + (sb / h) ^ 2) = Real.sqrt (pb ^ 2 + qb ^ 2) / h := by
      have h1 : 1 + (sb / h) ^ 2 = (Real.sqrt (pb ^ 2 + qb ^ 2) / h) ^ 2 := by
        field_simp [ne_of_gt hh_pos]; linarith [hhsb, hrb2]
      rw [h1, Real.sqrt_sq (div_nonneg (le_of_lt hrb_pos) (le_of_lt hh_pos))]
    have hsin_eq : Real.sin θ₁ = Real.sin θ₂ := by
      dsimp only [θ₁, θ₂]
      rw [Real.sin_sub, Real.sin_sub, hsin_a, hsin_b, hcos_a, hcos_b,
          Real.sin_arctan, Real.sin_arctan, Real.cos_arctan, Real.cos_arctan, hsq_a, hsq_b]
      field_simp [ne_of_gt hh_pos, ne_of_gt hra_pos, ne_of_gt hrb_pos]
      have : h * (sb - sa) = pb * qa - pa * qb := by rw [hsb_sa, hhd]
      linarith
    have hcos2_nn : 0 ≤ Real.cos θ₂ := by
      dsimp only [θ₂]
      rw [Real.cos_sub, Real.cos_arctan, Real.cos_arctan, Real.sin_arctan, Real.sin_arctan, hsq_a, hsq_b]
      have hdot : h ^ 2 + sb * sa = pa * pb + qa * qb := by
        dsimp only [h, sa, sb]
        have hne : d ≠ 0 := ne_of_gt hd_pos
        field_simp [hne]
        rw [hd2]
        dsimp only [dp, dq]
        ring
      have hnum : 0 ≤ h ^ 2 + sb * sa := by rw [hdot]; positivity
      have heq : 1 / (Real.sqrt (pb ^ 2 + qb ^ 2) / h) * (1 / (Real.sqrt (pa ^ 2 + qa ^ 2) / h)) +
          sb / h / (Real.sqrt (pb ^ 2 + qb ^ 2) / h) * (sa / h / (Real.sqrt (pa ^ 2 + qa ^ 2) / h)) =
          (h ^ 2 + sb * sa) / (Real.sqrt (pa ^ 2 + qa ^ 2) * Real.sqrt (pb ^ 2 + qb ^ 2)) := by
        field_simp [ne_of_gt hh_pos, ne_of_gt hra_pos, ne_of_gt hrb_pos]
      rw [heq]
      exact div_nonneg hnum (mul_nonneg (le_of_lt hra_pos) (le_of_lt hrb_pos))
    have hθ₁_lo : 0 ≤ θ₁ := by
      dsimp only [θ₁, ang]
      apply sub_nonneg.mpr
      apply Real.arcsin_le_arcsin
      rw [div_le_div_iff₀ hra_pos hrb_pos]
      apply le_of_sq_le_sq_nonneg (mul_nonneg hpb (le_of_lt hra_pos))
      rw [mul_pow, mul_pow, hra2, hrb2]
      have hdiff : pb ^ 2 * (pa ^ 2 + qa ^ 2) - pa ^ 2 * (pb ^ 2 + qb ^ 2) =
          (pb * qa - pa * qb) * (pb * qa + pa * qb) := by ring
      have hpos : 0 ≤ (pb * qa - pa * qb) * (pb * qa + pa * qb) := by
        have : 0 ≤ pb * qa + pa * qb := by positivity
        exact mul_nonneg (le_of_lt hdet_pos) this
      linarith
    have hθ₁_hi : θ₁ ≤ Real.pi / 2 := by
      dsimp only [θ₁, ang]
      have h1 : Real.arcsin (pb / Real.sqrt (pb ^ 2 + qb ^ 2)) ≤ Real.pi / 2 :=
        Real.arcsin_le_pi_div_two _
      have h2 : 0 ≤ Real.arcsin (pa / Real.sqrt (pa ^ 2 + qa ^ 2)) :=
        Real.arcsin_nonneg.mpr hpa_nn
      linarith
    have hθ₂_lo : 0 ≤ θ₂ := by
      dsimp only [θ₂]
      apply sub_nonneg.mpr
      have harctan_mono : Monotone Real.arctan :=
        monotone_of_deriv_nonneg (fun t => (Real.hasDerivAt_arctan t).differentiableAt)
          (fun t => by rw [(Real.hasDerivAt_arctan t).deriv]; positivity)
      exact harctan_mono (div_le_div_of_nonneg_right (by linarith) (le_of_lt hh_pos))
    have hθ₂_hi : θ₂ ≤ Real.pi / 2 := by
      by_contra hgt
      push Not at hgt
      have hlt_pi : θ₂ < Real.pi + Real.pi / 2 := by
        have h1 := Real.arctan_lt_pi_div_two (sb / h)
        have h2 := Real.neg_pi_div_two_lt_arctan (sa / h)
        have hpi := Real.pi_pos
        linarith
      have hneg := Real.cos_neg_of_pi_div_two_lt_of_lt hgt hlt_pi
      linarith
    have hpi : 0 < Real.pi := Real.pi_pos
    calc θ₁ = Real.arcsin (Real.sin θ₁) := (Real.arcsin_sin (by linarith) hθ₁_hi).symm
      _ = Real.arcsin (Real.sin θ₂) := by rw [hsin_eq]
      _ = θ₂ := Real.arcsin_sin (by linarith) hθ₂_hi
  rw [hang_eq]
  exact hcap

/-- Lower bound on perpendicular distance `h_r` from the origin to a supporting edge of the hull. -/
lemma edge_height_ge {P Q x₁ x₂ y₁ y₂ : ℕ} (hP : 2 ≤ P) (hQ : 2 ≤ Q)
    (hx : x₁ < x₂) (hy : y₂ < y₁)
    (hsup : ∀ z ≤ P, (y₁ - y₂) * z + (x₂ - x₁) * hCol P Q z ≤ (y₁ - y₂) * x₁ + (x₂ - x₁) * y₁) :
    let dp := ((x₂ - x₁ : ℕ) : ℝ) / (P : ℝ)
    let dq := ((y₁ - y₂ : ℕ) : ℝ) / (Q : ℝ)
    let d := Real.sqrt (dp ^ 2 + dq ^ 2)
    1 - 1 / (P : ℝ) - 1 / (Q : ℝ) ≤
      (((x₂ : ℝ) / P) * ((y₁ : ℝ) / Q) - ((x₁ : ℝ) / P) * ((y₂ : ℝ) / Q)) / d := by
  intro dp dq d
  have hPpos : (0 : ℝ) < (P : ℝ) := by positivity
  have hQpos : (0 : ℝ) < (Q : ℝ) := by positivity
  have hdp_pos : 0 < dp := by
    dsimp [dp]; exact div_pos (by exact_mod_cast (show 0 < x₂ - x₁ by omega)) hPpos
  have hdq_pos : 0 < dq := by
    dsimp [dq]; exact div_pos (by exact_mod_cast (show 0 < y₁ - y₂ by omega)) hQpos
  have hd_pos : 0 < d := Real.sqrt_pos.mpr (by positivity)
  have hd2 : d ^ 2 = dp ^ 2 + dq ^ 2 := Real.sq_sqrt (by positivity)
  set nx := dq / d
  set ny := dp / d
  have hnx_pos : 0 < nx := div_pos hdq_pos hd_pos
  have hny_pos : 0 < ny := div_pos hdp_pos hd_pos
  have hunit : nx ^ 2 + ny ^ 2 = 1 := by
    dsimp only [nx, ny]; field_simp [ne_of_gt hd_pos]; linarith [hd2]
  have hnx_lt1 : nx < 1 := by nlinarith
  have hny_lt1 : ny < 1 := by nlinarith
  have hh_eq : (((x₂ : ℝ) / P) * ((y₁ : ℝ) / Q) - ((x₁ : ℝ) / P) * ((y₂ : ℝ) / Q)) / d =
      nx * ((x₁ : ℝ) / P) + ny * ((y₁ : ℝ) / Q) := by
    dsimp only [nx, ny, dp, dq]
    have h1 : ((x₂ - x₁ : ℕ) : ℝ) = (x₂ : ℝ) - (x₁ : ℝ) := Nat.cast_sub (le_of_lt hx)
    have h2 : ((y₁ - y₂ : ℕ) : ℝ) = (y₁ : ℝ) - (y₂ : ℝ) := Nat.cast_sub (le_of_lt hy)
    rw [h1, h2]
    field_simp [ne_of_gt hd_pos, ne_of_gt hPpos, ne_of_gt hQpos]
    ring
  rw [hh_eq]
  have hsupR : ∀ z ≤ P, nx * ((z : ℝ) / P) + ny * ((hCol P Q z : ℝ) / Q) ≤
      nx * ((x₁ : ℝ) / P) + ny * ((y₁ : ℝ) / Q) := by
    intro z hz
    have hN : ((y₁ - y₂ : ℕ) : ℝ) * (z : ℝ) + ((x₂ - x₁ : ℕ) : ℝ) * (hCol P Q z : ℝ) ≤
        ((y₁ - y₂ : ℕ) : ℝ) * (x₁ : ℝ) + ((x₂ - x₁ : ℕ) : ℝ) * (y₁ : ℝ) := by
      exact_mod_cast hsup z hz
    have hdiv := div_le_div_of_nonneg_right hN (show (0 : ℝ) ≤ (P : ℝ) * (Q : ℝ) * d by positivity)
    have hL : nx * ((z : ℝ) / P) + ny * ((hCol P Q z : ℝ) / Q) =
        (((y₁ - y₂ : ℕ) : ℝ) * (z : ℝ) + ((x₂ - x₁ : ℕ) : ℝ) * (hCol P Q z : ℝ)) /
          ((P : ℝ) * (Q : ℝ) * d) := by
      dsimp only [nx, ny, dp, dq]; field_simp [ne_of_gt hd_pos, ne_of_gt hPpos, ne_of_gt hQpos]
    have hR : nx * ((x₁ : ℝ) / P) + ny * ((y₁ : ℝ) / Q) =
        (((y₁ - y₂ : ℕ) : ℝ) * (x₁ : ℝ) + ((x₂ - x₁ : ℕ) : ℝ) * (y₁ : ℝ)) /
          ((P : ℝ) * (Q : ℝ) * d) := by
      dsimp only [nx, ny, dp, dq]; field_simp [ne_of_gt hd_pos, ne_of_gt hPpos, ne_of_gt hQpos]
    rw [hL, hR]; exact hdiv
  set z := Nat.floor ((P : ℝ) * nx)
  have hz_le : (z : ℝ) ≤ (P : ℝ) * nx := Nat.floor_le (by positivity)
  have hz_ltP : z < P := by
    have : (z : ℝ) < (P : ℝ) := lt_of_le_of_lt hz_le (by nlinarith)
    exact_mod_cast this
  have hnx_lt : (P : ℝ) * nx < (z : ℝ) + 1 := Nat.lt_floor_add_one ((P : ℝ) * nx)
  by_cases hz0 : z = 0
  · have hnx_small : nx < 1 / (P : ℝ) := by
      rw [hz0, Nat.cast_zero, zero_add] at hnx_lt
      exact (lt_div_iff₀ hPpos).mpr (by linarith)
    have h0 := hsupR 0 (Nat.zero_le P)
    rw [hCol_zero, Nat.cast_zero, zero_div, mul_zero, zero_add, div_self (ne_of_gt hQpos), mul_one] at h0
    have hny_ge : 1 - nx ≤ ny := by nlinarith
    have hQinv : 0 < 1 / (Q : ℝ) := by positivity
    linarith
  · have hz1 : 1 ≤ z := by omega
    have hge := hCol_succ_sq_ge (by omega : 0 < P) (by omega : 0 < Q) hz1 hz_ltP
    have hgeR : (P : ℝ) ^ 2 * (Q : ℝ) ^ 2 ≤
        (Q : ℝ) ^ 2 * (z : ℝ) ^ 2 + (P : ℝ) ^ 2 * ((hCol P Q z : ℝ) + 1) ^ 2 := by
      exact_mod_cast hge
    have hzp_le : (z : ℝ) / P ≤ nx := (div_le_iff₀ hPpos).mpr (by linarith)
    have hhq_ge : ny ≤ ((hCol P Q z : ℝ) + 1) / Q := by
      have hsq : ((z : ℝ) / P) ^ 2 + (((hCol P Q z : ℝ) + 1) / Q) ^ 2 ≥ 1 := by
        have h1 : ((z : ℝ) / P) ^ 2 + (((hCol P Q z : ℝ) + 1) / Q) ^ 2 =
            ((Q : ℝ) ^ 2 * (z : ℝ) ^ 2 + (P : ℝ) ^ 2 * ((hCol P Q z : ℝ) + 1) ^ 2) /
              ((P : ℝ) ^ 2 * (Q : ℝ) ^ 2) := by
          field_simp [ne_of_gt hPpos, ne_of_gt hQpos]
        rw [h1, ge_iff_le, one_le_div (by positivity)]
        exact hgeR
      have hzsq : ((z : ℝ) / P) ^ 2 ≤ nx ^ 2 := pow_le_pow_left₀ (by positivity) hzp_le 2
      have hsq2 : ny ^ 2 ≤ (((hCol P Q z : ℝ) + 1) / Q) ^ 2 := by linarith
      exact le_of_sq_le_sq_nonneg (by positivity) hsq2
    have hzp_gt : nx - 1 / (P : ℝ) < (z : ℝ) / P := by
      have : (P : ℝ) * (nx - 1 / (P : ℝ)) < (z : ℝ) := by
        rw [mul_sub, mul_one_div_cancel (ne_of_gt hPpos)]; linarith
      exact (lt_div_iff₀ hPpos).mpr (by linarith)
    have hhq_ge2 : ny - 1 / (Q : ℝ) ≤ (hCol P Q z : ℝ) / Q := by
      have : ((hCol P Q z : ℝ) + 1) / Q = (hCol P Q z : ℝ) / Q + 1 / Q := add_div _ _ _
      linarith
    have hsupz := hsupR z (le_of_lt hz_ltP)
    have h1 : nx ^ 2 - nx * (1 / (P : ℝ)) ≤ nx * ((z : ℝ) / P) := by
      have := mul_le_mul_of_nonneg_left (le_of_lt hzp_gt) (le_of_lt hnx_pos)
      linarith
    have h2 : ny ^ 2 - ny * (1 / (Q : ℝ)) ≤ ny * ((hCol P Q z : ℝ) / Q) := by
      have := mul_le_mul_of_nonneg_left hhq_ge2 (le_of_lt hny_pos)
      linarith
    have h3 : nx * (1 / (P : ℝ)) ≤ 1 / (P : ℝ) := by
      simpa using mul_le_mul_of_nonneg_right (le_of_lt hnx_lt1) (show (0 : ℝ) ≤ 1 / (P : ℝ) by positivity)
    have h4 : ny * (1 / (Q : ℝ)) ≤ 1 / (Q : ℝ) := by
      simpa using mul_le_mul_of_nonneg_right (le_of_lt hny_lt1) (show (0 : ℝ) ≤ 1 / (Q : ℝ) by positivity)
    linarith

/-! ### Section 5: Master Chain Inequality, 9-Pair `β = 1/12` Bound, and Core Integer Theorem -/

lemma master_chain_bound {P Q : ℕ} (hP : 2 ≤ P) (hQ : 2 ≤ Q) :
    let h := hCol P Q
    let es := buildEdges h P P 0 (Nat.zero_le P) le_rfl (fun z hz1 _ => by
      dsimp only [h]; rw [hCol_zero]; exact hCol_lt_Q (by omega) (by omega) hz1)
    ((countS P Q : ℝ) ≤
      (Real.pi / 4) * (P : ℝ) * (Q : ℝ) - ((P : ℝ) + (Q : ℝ)) / 2 +
      (es.map (fun e =>
        let dx := e.x₂ - e.x₁
        let dy := h e.x₁ - h e.x₂
        let m := Nat.gcd dx dy
        let d := Real.sqrt (((dx : ℝ) / P) ^ 2 + ((dy : ℝ) / Q) ^ 2)
        (m : ℝ) / 2 - (1 / 12 : ℝ) * (1 - 1 / (P : ℝ) - 1 / (Q : ℝ)) * (P : ℝ) * (Q : ℝ) * d ^ 3)).sum) ∧
    ((es.map (fun e => e.x₂ - e.x₁)).sum = P) ∧
    ((es.map (fun e => h e.x₁ - h e.x₂)).sum = Q) ∧
    (es.Pairwise (fun e₁ e₂ =>
      (h e₁.x₁ - h e₁.x₂) * (e₂.x₂ - e₂.x₁) < (h e₂.x₁ - h e₂.x₂) * (e₁.x₂ - e₁.x₁))) := by
  set h := hCol P Q
  have hneg0 : ∀ z, 0 < z → z ≤ P → h z < h 0 := by
    intro z hz1 _; dsimp only [h]; rw [hCol_zero]; exact hCol_lt_Q (by omega) (by omega) hz1
  set es := buildEdges h P P 0 (Nat.zero_le P) le_rfl hneg0
  obtain ⟨hsum_eq, hdx_sum0, hdy_sum0, hpw, _, hsup⟩ :=
    buildEdges_props h P P 0 (Nat.zero_le P) le_rfl hneg0
  have hdx_sum : (es.map (fun e => e.x₂ - e.x₁)).sum = P := by
    simpa [es] using hdx_sum0
  have h0Q : h 0 = Q := hCol_zero P Q
  have hP0 : h P = 0 := hCol_self P Q (by omega)
  have hdy_sum : (es.map (fun e => h e.x₁ - h e.x₂)).sum = Q := by
    simpa [es, h0Q, hP0] using hdy_sum0
  have hPpos : (0 : ℝ) < (P : ℝ) := by positivity
  have hQpos : (0 : ℝ) < (Q : ℝ) := by positivity
  have hcount_eq : countS P Q = ∑ i ∈ Finset.Ico 1 (P + 1), h i := by
    unfold countS
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ P), hP0, add_zero]
  have hseg_each : ∀ e ∈ es,
      ((∑ i ∈ Finset.Ico (e.x₁ + 1) (e.x₂ + 1), h i : ℕ) : ℝ) ≤
        ((e.x₂ - e.x₁ : ℕ) : ℝ) * ((h e.x₁ : ℝ) + (h e.x₂ : ℝ)) / 2 -
        (((e.x₂ - e.x₁ : ℕ) : ℝ) + ((h e.x₁ - h e.x₂ : ℕ) : ℝ)) / 2 +
        (Nat.gcd (e.x₂ - e.x₁) (h e.x₁ - h e.x₂) : ℝ) / 2 := by
    intro e _
    have hN := segment_sum_bound (h := h) e.hx e.hy
      (fun i hi => by
        simp only [Finset.mem_Ico] at hi
        exact e.hmax i hi.1 (le_trans (le_of_lt hi.2) e.hxP))
      le_rfl
    have hR' : ((2 * ∑ i ∈ Finset.Ico (e.x₁ + 1) (e.x₂ + 1), h i + (e.x₂ - e.x₁) + (h e.x₁ - h e.x₂) : ℕ) : ℝ) ≤
        (((e.x₂ - e.x₁) * (h e.x₁ + h e.x₂) + Nat.gcd (e.x₂ - e.x₁) (h e.x₁ - h e.x₂) : ℕ) : ℝ) := by
      exact_mod_cast hN
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hR'
    linarith
  have hcap_each : ∀ e ∈ es,
      (1 / 12 : ℝ) * (1 - 1 / (P : ℝ) - 1 / (Q : ℝ)) * (P : ℝ) * (Q : ℝ) *
        (Real.sqrt ((((e.x₂ - e.x₁ : ℕ) : ℝ) / P) ^ 2 + (((h e.x₁ - h e.x₂ : ℕ) : ℝ) / Q) ^ 2)) ^ 3 +
      ((e.x₂ : ℝ) * (h e.x₁ : ℝ) - (e.x₁ : ℝ) * (h e.x₂ : ℝ)) / 2 ≤
      (P : ℝ) * (Q : ℝ) / 2 *
        (ang ((e.x₂ : ℝ) / P) ((h e.x₂ : ℝ) / Q) - ang ((e.x₁ : ℝ) / P) ((h e.x₁ : ℝ) / Q)) := by
    intro e he
    have ha1 : ((e.x₁ : ℝ) / P) ^ 2 + ((h e.x₁ : ℝ) / Q) ^ 2 ≤ 1 := by
      have hsq : (Q : ℝ) ^ 2 * (e.x₁ : ℝ) ^ 2 + (P : ℝ) ^ 2 * (h e.x₁ : ℝ) ^ 2 ≤
          (P : ℝ) ^ 2 * (Q : ℝ) ^ 2 := by
        exact_mod_cast hCol_sq_le (by omega) (by omega) (le_trans (le_of_lt e.hx) e.hxP)
      have h1 : ((e.x₁ : ℝ) / P) ^ 2 + ((h e.x₁ : ℝ) / Q) ^ 2 =
          ((Q : ℝ) ^ 2 * (e.x₁ : ℝ) ^ 2 + (P : ℝ) ^ 2 * (h e.x₁ : ℝ) ^ 2) /
            ((P : ℝ) ^ 2 * (Q : ℝ) ^ 2) := by
        field_simp [ne_of_gt hPpos, ne_of_gt hQpos]
      rw [h1, div_le_one (by positivity)]; exact hsq
    have hb1 : ((e.x₂ : ℝ) / P) ^ 2 + ((h e.x₂ : ℝ) / Q) ^ 2 ≤ 1 := by
      have hsq : (Q : ℝ) ^ 2 * (e.x₂ : ℝ) ^ 2 + (P : ℝ) ^ 2 * (h e.x₂ : ℝ) ^ 2 ≤
          (P : ℝ) ^ 2 * (Q : ℝ) ^ 2 := by
        exact_mod_cast hCol_sq_le (by omega) (by omega) e.hxP
      have h1 : ((e.x₂ : ℝ) / P) ^ 2 + ((h e.x₂ : ℝ) / Q) ^ 2 =
          ((Q : ℝ) ^ 2 * (e.x₂ : ℝ) ^ 2 + (P : ℝ) ^ 2 * (h e.x₂ : ℝ) ^ 2) /
            ((P : ℝ) ^ 2 * (Q : ℝ) ^ 2) := by
        field_simp [ne_of_gt hPpos, ne_of_gt hQpos]
      rw [h1, div_le_one (by positivity)]; exact hsq
    have hrc := edge_radial_cap
      (by positivity : 0 ≤ (e.x₁ : ℝ) / P) (by positivity : 0 ≤ (h e.x₁ : ℝ) / Q)
      (by positivity : 0 ≤ (e.x₂ : ℝ) / P) (by positivity : 0 ≤ (h e.x₂ : ℝ) / Q)
      (div_lt_div_of_pos_right (by exact_mod_cast e.hx) hPpos)
      (div_lt_div_of_pos_right (by exact_mod_cast e.hy) hQpos)
      ha1 hb1
    have hht := edge_height_ge hP hQ e.hx e.hy (fun z hz => hsup e he z (Nat.zero_le z) hz)
    have hdp_eq : (e.x₂ : ℝ) / P - (e.x₁ : ℝ) / P = ((e.x₂ - e.x₁ : ℕ) : ℝ) / P := by
      rw [Nat.cast_sub (le_of_lt e.hx), sub_div]
    have hdq_eq : (h e.x₁ : ℝ) / Q - (h e.x₂ : ℝ) / Q = ((h e.x₁ - h e.x₂ : ℕ) : ℝ) / Q := by
      rw [Nat.cast_sub (le_of_lt e.hy), sub_div]
    dsimp only at hrc hht
    rw [hdp_eq, hdq_eq] at hrc
    set d := Real.sqrt ((((e.x₂ - e.x₁ : ℕ) : ℝ) / P) ^ 2 + (((h e.x₁ - h e.x₂ : ℕ) : ℝ) / Q) ^ 2)
    have hd_nn : 0 ≤ d ^ 3 := by positivity
    have hmul : (1 / 12 : ℝ) * (1 - 1 / (P : ℝ) - 1 / (Q : ℝ)) * d ^ 3 ≤
        (1 / 2 : ℝ) * (ang ((e.x₂ : ℝ) / P) ((h e.x₂ : ℝ) / Q) - ang ((e.x₁ : ℝ) / P) ((h e.x₁ : ℝ) / Q) -
          ((e.x₂ : ℝ) / P * ((h e.x₁ : ℝ) / Q) - (e.x₁ : ℝ) / P * ((h e.x₂ : ℝ) / Q))) := by
      have hstep := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hht (by norm_num : (0 : ℝ) ≤ 1 / 12)) hd_nn
      linarith
    have hPQ_pos : 0 < (P : ℝ) * (Q : ℝ) := by positivity
    have hscaled := mul_le_mul_of_nonneg_left hmul (le_of_lt hPQ_pos)
    have hdet_scale : (P : ℝ) * (Q : ℝ) *
        ((e.x₂ : ℝ) / P * ((h e.x₁ : ℝ) / Q) - (e.x₁ : ℝ) / P * ((h e.x₂ : ℝ) / Q)) =
        (e.x₂ : ℝ) * (h e.x₁ : ℝ) - (e.x₁ : ℝ) * (h e.x₂ : ℝ) := by
      field_simp [ne_of_gt hPpos, ne_of_gt hQpos]
    linarith
  have htelesc : ∀ (fuel x : ℕ) (hxP : x ≤ P) (hfuel : P - x ≤ fuel)
      (hneg : ∀ z, x < z → z ≤ P → h z < h x) (f : ℕ → ℝ),
      ((buildEdges h P fuel x hxP hfuel hneg).map (fun e => f e.x₂ - f e.x₁)).sum = f P - f x := by
    intro fuel
    induction fuel with
    | zero =>
      intro x hxP hfuel _ f
      have : x = P := by omega
      subst this; simp [buildEdges]
    | succ fuel ih =>
      intro x hxP hfuel hneg f
      by_cases hlt : x < P
      · simp only [buildEdges, hlt, ↓reduceDIte, List.map_cons, List.sum_cons]
        rw [ih]; ring
      · have : x = P := by omega
        subst this; simp [buildEdges]
  have htele_ang : (es.map (fun e =>
      ang ((e.x₂ : ℝ) / P) ((h e.x₂ : ℝ) / Q) - ang ((e.x₁ : ℝ) / P) ((h e.x₁ : ℝ) / Q))).sum =
      Real.pi / 2 := by
    have := htelesc P 0 (Nat.zero_le P) le_rfl hneg0 (fun x => ang ((x : ℝ) / P) ((h x : ℝ) / Q))
    rw [this, div_self (ne_of_gt hPpos), hP0, Nat.cast_zero, zero_div,
        ang_one_zero, zero_div, h0Q, div_self (ne_of_gt hQpos), ang_zero_one, sub_zero]
  have htele_xy : (es.map (fun e =>
      (e.x₂ : ℝ) * (h e.x₂ : ℝ) - (e.x₁ : ℝ) * (h e.x₁ : ℝ))).sum = 0 := by
    have := htelesc P 0 (Nat.zero_le P) le_rfl hneg0 (fun x => (x : ℝ) * (h x : ℝ))
    rw [this, hP0, Nat.cast_zero, mul_zero, zero_mul, sub_zero]
  have hlist_sum_le : ∀ (l : List (ChainEdge h P)) (f g : ChainEdge h P → ℝ),
      (∀ a ∈ l, f a ≤ g a) → (l.map f).sum ≤ (l.map g).sum := by
    intro l f g hle
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (hle a (List.mem_cons_self ..)) (ih (fun x hx => hle x (List.mem_cons_of_mem _ hx)))
  have hlist_add : ∀ (l : List (ChainEdge h P)) (f g : ChainEdge h P → ℝ),
      (l.map (fun a => f a + g a)).sum = (l.map f).sum + (l.map g).sum := by
    intro l f g
    induction l with
    | nil => simp
    | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  have hlist_sub : ∀ (l : List (ChainEdge h P)) (f g : ChainEdge h P → ℝ),
      (l.map (fun a => f a - g a)).sum = (l.map f).sum - (l.map g).sum := by
    intro l f g
    induction l with
    | nil => simp
    | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  have hlist_cmul : ∀ (l : List (ChainEdge h P)) (c : ℝ) (f : ChainEdge h P → ℝ),
      (l.map (fun a => c * f a)).sum = c * (l.map f).sum := by
    intro l c f
    induction l with
    | nil => simp
    | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  have hlist_cast : ∀ (l : List (ChainEdge h P)) (f : ChainEdge h P → ℕ),
      ((l.map f).sum : ℝ) = (l.map (fun e => (f e : ℝ))).sum := by
    intro l f
    induction l with
    | nil => simp
    | cons a t ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
  have hsum_cast : (countS P Q : ℝ) =
      (es.map (fun e => ((∑ i ∈ Finset.Ico (e.x₁ + 1) (e.x₂ + 1), h i : ℕ) : ℝ))).sum := by
    rw [hcount_eq, hsum_eq, hlist_cast]
  have hsum_dxR : (es.map (fun e => ((e.x₂ - e.x₁ : ℕ) : ℝ))).sum = (P : ℝ) := by
    rw [← hlist_cast]; exact_mod_cast hdx_sum
  have hsum_dyR : (es.map (fun e => ((h e.x₁ - h e.x₂ : ℕ) : ℝ))).sum = (Q : ℝ) := by
    rw [← hlist_cast]; exact_mod_cast hdy_sum
  have htrap_eq : (es.map (fun e => ((e.x₂ - e.x₁ : ℕ) : ℝ) * ((h e.x₁ : ℝ) + (h e.x₂ : ℝ)) / 2)).sum =
      (es.map (fun e => ((e.x₂ : ℝ) * (h e.x₁ : ℝ) - (e.x₁ : ℝ) * (h e.x₂ : ℝ)) / 2)).sum := by
    have hpt : (es.map (fun e => ((e.x₂ - e.x₁ : ℕ) : ℝ) * ((h e.x₁ : ℝ) + (h e.x₂ : ℝ)) / 2)).sum =
        (es.map (fun e => ((e.x₂ : ℝ) * (h e.x₁ : ℝ) - (e.x₁ : ℝ) * (h e.x₂ : ℝ)) / 2 +
          ((e.x₂ : ℝ) * (h e.x₂ : ℝ) - (e.x₁ : ℝ) * (h e.x₁ : ℝ)) / 2)).sum := by
      congr 1
      apply List.map_congr_left
      intro e _
      rw [Nat.cast_sub (le_of_lt e.hx)]; ring
    rw [hpt, hlist_add]
    have h0 : (es.map (fun e => ((e.x₂ : ℝ) * (h e.x₂ : ℝ) - (e.x₁ : ℝ) * (h e.x₁ : ℝ)) / 2)).sum = 0 := by
      have hhalf : (es.map (fun e => ((e.x₂ : ℝ) * (h e.x₂ : ℝ) - (e.x₁ : ℝ) * (h e.x₁ : ℝ)) / 2)) =
          (es.map (fun e => (1 / 2 : ℝ) * ((e.x₂ : ℝ) * (h e.x₂ : ℝ) - (e.x₁ : ℝ) * (h e.x₁ : ℝ)))) := by
        apply List.map_congr_left; intro e _; ring
      rw [hhalf, hlist_cmul, htele_xy, mul_zero]
    linarith
  have hseg_tot := hlist_sum_le es _ _ hseg_each
  have hcap_tot := hlist_sum_le es _ _ hcap_each
  rw [hlist_add, hlist_cmul es ((P : ℝ) * (Q : ℝ) / 2), htele_ang] at hcap_tot
  rw [hlist_add, hlist_sub, htrap_eq] at hseg_tot
  have hdxdy_sum : (es.map (fun e => (((e.x₂ - e.x₁ : ℕ) : ℝ) + ((h e.x₁ - h e.x₂ : ℕ) : ℝ)) / 2)).sum =
      ((P : ℝ) + (Q : ℝ)) / 2 := by
    have hhalf : (es.map (fun e => (((e.x₂ - e.x₁ : ℕ) : ℝ) + ((h e.x₁ - h e.x₂ : ℕ) : ℝ)) / 2)) =
        (es.map (fun e => (1 / 2 : ℝ) * (((e.x₂ - e.x₁ : ℕ) : ℝ) + ((h e.x₁ - h e.x₂ : ℕ) : ℝ)))) := by
      apply List.map_congr_left; intro e _; ring
    rw [hhalf, hlist_cmul, hlist_add, hsum_dxR, hsum_dyR]; ring
  rw [hdxdy_sum, ← hsum_cast] at hseg_tot
  dsimp only
  rw [hlist_sub]
  refine ⟨by linarith, hdx_sum, hdy_sum, hpw.imp (fun h => h.2)⟩

/-- Case 1 (Trapezoid bound): follows in 3 lines from `master_chain_bound` via `m ≤ dx` ⇒ `∑ m ≤ P`. -/
lemma countS_le_trapezoid {P Q : ℕ} (hP : 2 ≤ P) (hQ : 2 ≤ Q) :
    (countS P Q : ℝ) ≤ (Real.pi / 4) * (P : ℝ) * (Q : ℝ) - (Q : ℝ) / 2 := by
  obtain ⟨hmaster, hdx_sum, _, _⟩ := master_chain_bound hP hQ
  set h := hCol P Q
  set es := buildEdges h P P 0 (Nat.zero_le P) le_rfl (fun z hz1 _ => by
    dsimp only [h]; rw [hCol_zero]; exact hCol_lt_Q (by omega) (by omega) hz1)
  have h1 : (es.map (fun e =>
      (Nat.gcd (e.x₂ - e.x₁) (h e.x₁ - h e.x₂) : ℝ) / 2 -
      (1 / 12 : ℝ) * (1 - 1 / (P : ℝ) - 1 / (Q : ℝ)) * (P : ℝ) * (Q : ℝ) *
        (Real.sqrt ((((e.x₂ - e.x₁ : ℕ) : ℝ) / P) ^ 2 + (((h e.x₁ - h e.x₂ : ℕ) : ℝ) / Q) ^ 2)) ^ 3)).sum ≤
      (P : ℝ) / 2 := by
    have hle_each : ∀ e ∈ es,
        (Nat.gcd (e.x₂ - e.x₁) (h e.x₁ - h e.x₂) : ℝ) / 2 -
        (1 / 12 : ℝ) * (1 - 1 / (P : ℝ) - 1 / (Q : ℝ)) * (P : ℝ) * (Q : ℝ) *
          (Real.sqrt ((((e.x₂ - e.x₁ : ℕ) : ℝ) / P) ^ 2 + (((h e.x₁ - h e.x₂ : ℕ) : ℝ) / Q) ^ 2)) ^ 3 ≤
        ((e.x₂ - e.x₁ : ℕ) : ℝ) / 2 := by
      intro e _
      have hgcd_le : Nat.gcd (e.x₂ - e.x₁) (h e.x₁ - h e.x₂) ≤ e.x₂ - e.x₁ :=
        Nat.gcd_le_left _ (by have := e.hx; omega)
      have hgcdR : (Nat.gcd (e.x₂ - e.x₁) (h e.x₁ - h e.x₂) : ℝ) ≤ ((e.x₂ - e.x₁ : ℕ) : ℝ) := by
        exact_mod_cast hgcd_le
      have h1PQ : (0 : ℝ) ≤ 1 - 1 / (P : ℝ) - 1 / (Q : ℝ) := by
        have hP2 : (2 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
        have hQ2 : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
        have : 1 / (P : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hP2
        have : 1 / (Q : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hQ2
        linarith
      have hcap_nn : (0 : ℝ) ≤ (1 / 12 : ℝ) * (1 - 1 / (P : ℝ) - 1 / (Q : ℝ)) * (P : ℝ) * (Q : ℝ) *
          (Real.sqrt ((((e.x₂ - e.x₁ : ℕ) : ℝ) / P) ^ 2 + (((h e.x₁ - h e.x₂ : ℕ) : ℝ) / Q) ^ 2)) ^ 3 := by
        positivity
      linarith
    have hsum_le : ∀ (l : List (ChainEdge h P)) (f g : ChainEdge h P → ℝ),
        (∀ a ∈ l, f a ≤ g a) → (l.map f).sum ≤ (l.map g).sum := by
      intro l f g hle
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons]
        exact add_le_add (hle a (List.mem_cons_self ..)) (ih (fun x hx => hle x (List.mem_cons_of_mem _ hx)))
    have hstep := hsum_le es _ _ hle_each
    have hdxR : (es.map (fun e => ((e.x₂ - e.x₁ : ℕ) : ℝ) / 2)).sum = (P : ℝ) / 2 := by
      have hcast : ((es.map (fun e => (e.x₂ - e.x₁ : ℕ))).sum : ℝ) = (P : ℝ) := by exact_mod_cast hdx_sum
      rw [← hcast]
      clear hmaster hdx_sum hle_each hstep hcast
      induction es with
      | nil => simp
      | cons e t ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_div, ih]
    linarith
  linarith

/-- One-line cubic polynomial bound: if `4 a^3 ≤ 27 c K^2`, then `a m - c m^3 ≤ K`. -/
lemma cubic_amgm_bound {a c K m : ℝ} (ha : 0 ≤ a) (hK : 0 < K) (hm : 0 ≤ m)
    (hcond : 4 * a ^ 3 ≤ 27 * c * K ^ 2) :
    a * m - c * m ^ 3 ≤ K := by
  have hpoly : 0 ≤ (2 * a * m - 3 * K) ^ 2 * (a * m + 3 * K) := by positivity
  have h1 : 27 * K ^ 2 * (K - a * m + c * m ^ 3) =
      (2 * a * m - 3 * K) ^ 2 * (a * m + 3 * K) + (27 * c * K ^ 2 - 4 * a ^ 3) * m ^ 3 := by ring
  have h2 : 0 ≤ (27 * c * K ^ 2 - 4 * a ^ 3) * m ^ 3 := by
    have : 0 ≤ 27 * c * K ^ 2 - 4 * a ^ 3 := by linarith
    positivity
  have h3 : 0 ≤ 27 * K ^ 2 * (K - a * m + c * m ^ 3) := by linarith
  have hK2 : 0 < 27 * K ^ 2 := by positivity
  nlinarith

/-- Per-primitive-pair cubic bound using AM-GM `(u/P)^2 + (v/Q)^2 ≥ 2uv/(PQ)` and `(P+Q)/√(PQ) ≥ 2`. -/
lemma pair_cubic_bound {P Q u v m : ℕ} {h0 a K : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hu : 0 < u) (hv : 0 < v)
    (hh0 : 0 < h0) (ha : 0 ≤ a) (hK : 0 < K)
    (hcheck : 16 * a ^ 6 ≤ 162 * h0 ^ 2 * ((u : ℝ) * (v : ℝ)) ^ 3 * K ^ 4) :
    let d := Real.sqrt ((((m * u : ℕ) : ℝ) / P) ^ 2 + (((m * v : ℕ) : ℝ) / Q) ^ 2)
    a * (m : ℝ) - (1 / 12 : ℝ) * h0 * (P : ℝ) * (Q : ℝ) * d ^ 3 ≤ K * Real.sqrt ((P : ℝ) + (Q : ℝ)) := by
  intro d
  have hPr : (0 : ℝ) < (P : ℝ) := by positivity
  have hQr : (0 : ℝ) < (Q : ℝ) := by positivity
  have hur : (0 : ℝ) < (u : ℝ) := by positivity
  have hvr : (0 : ℝ) < (v : ℝ) := by positivity
  have hPQ : 0 < (P : ℝ) * (Q : ℝ) := by positivity
  have hS : 0 < (P : ℝ) + (Q : ℝ) := by positivity
  set r := Real.sqrt (((u : ℝ) / P) ^ 2 + ((v : ℝ) / Q) ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hd_eq : d = (m : ℝ) * r := by
    dsimp only [d, r]
    have h1 : (((m * u : ℕ) : ℝ) / P) ^ 2 + (((m * v : ℕ) : ℝ) / Q) ^ 2 =
        (m : ℝ) ^ 2 * (((u : ℝ) / P) ^ 2 + ((v : ℝ) / Q) ^ 2) := by
      push_cast; ring
    rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [hd_eq, mul_pow]
  set c := (1 / 12 : ℝ) * h0 * (P : ℝ) * (Q : ℝ) * r ^ 3
  have hc_pos : 0 < c := by positivity
  have hKS_pos : 0 < K * Real.sqrt ((P : ℝ) + (Q : ℝ)) := by positivity
  have hgoal : a * (m : ℝ) - c * (m : ℝ) ^ 3 ≤ K * Real.sqrt ((P : ℝ) + (Q : ℝ)) := by
    apply cubic_amgm_bound ha hKS_pos (by positivity)
    have hr2_ge : 2 * ((u : ℝ) * (v : ℝ)) / ((P : ℝ) * (Q : ℝ)) ≤ r ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      have hsq : 0 ≤ ((u : ℝ) / P - (v : ℝ) / Q) ^ 2 := sq_nonneg _
      have : ((u : ℝ) / P) ^ 2 + ((v : ℝ) / Q) ^ 2 - 2 * ((u : ℝ) * (v : ℝ)) / ((P : ℝ) * (Q : ℝ)) =
          ((u : ℝ) / P - (v : ℝ) / Q) ^ 2 := by
        field_simp [ne_of_gt hPr, ne_of_gt hQr]; ring
      linarith
    have hr6_ge : 8 * ((u : ℝ) * (v : ℝ)) ^ 3 / ((P : ℝ) * (Q : ℝ)) ^ 3 ≤ (r ^ 3) ^ 2 := by
      have hpow := pow_le_pow_left₀ (by positivity) hr2_ge 3
      calc 8 * ((u : ℝ) * (v : ℝ)) ^ 3 / ((P : ℝ) * (Q : ℝ)) ^ 3
          = (2 * ((u : ℝ) * (v : ℝ)) / ((P : ℝ) * (Q : ℝ))) ^ 3 := by ring
        _ ≤ (r ^ 2) ^ 3 := hpow
        _ = (r ^ 3) ^ 2 := by ring
    have hPQ_S : 4 * ((P : ℝ) * (Q : ℝ)) ≤ ((P : ℝ) + (Q : ℝ)) ^ 2 := by
      nlinarith [sq_nonneg ((P : ℝ) - (Q : ℝ))]
    have hsqK : (K * Real.sqrt ((P : ℝ) + (Q : ℝ))) ^ 2 = K ^ 2 * ((P : ℝ) + (Q : ℝ)) := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt hS)]
    have hsq_rhs : (4 * a ^ 3) ^ 2 ≤ (27 * c * (K * Real.sqrt ((P : ℝ) + (Q : ℝ))) ^ 2) ^ 2 := by
      rw [hsqK]
      have hc2 : (27 * c * (K ^ 2 * ((P : ℝ) + (Q : ℝ)))) ^ 2 =
          (81 / 16 : ℝ) * h0 ^ 2 * ((P : ℝ) * (Q : ℝ)) ^ 2 * (r ^ 3) ^ 2 *
            K ^ 4 * ((P : ℝ) + (Q : ℝ)) ^ 2 := by
        dsimp only [c]; ring
      rw [hc2]
      have hstep1 : (81 / 16 : ℝ) * h0 ^ 2 * ((P : ℝ) * (Q : ℝ)) ^ 2 *
            (8 * ((u : ℝ) * (v : ℝ)) ^ 3 / ((P : ℝ) * (Q : ℝ)) ^ 3) *
            K ^ 4 * (4 * ((P : ℝ) * (Q : ℝ))) ≤
          (81 / 16 : ℝ) * h0 ^ 2 * ((P : ℝ) * (Q : ℝ)) ^ 2 * (r ^ 3) ^ 2 *
            K ^ 4 * ((P : ℝ) + (Q : ℝ)) ^ 2 := by
        have hA : 0 ≤ (81 / 16 : ℝ) * h0 ^ 2 * ((P : ℝ) * (Q : ℝ)) ^ 2 * K ^ 4 := by positivity
        have h1 : (8 * ((u : ℝ) * (v : ℝ)) ^ 3 / ((P : ℝ) * (Q : ℝ)) ^ 3) * (4 * ((P : ℝ) * (Q : ℝ))) ≤
            (r ^ 3) ^ 2 * ((P : ℝ) + (Q : ℝ)) ^ 2 :=
          mul_le_mul hr6_ge hPQ_S (by positivity) (by positivity)
        calc (81 / 16 : ℝ) * h0 ^ 2 * ((P : ℝ) * (Q : ℝ)) ^ 2 *
              (8 * ((u : ℝ) * (v : ℝ)) ^ 3 / ((P : ℝ) * (Q : ℝ)) ^ 3) *
              K ^ 4 * (4 * ((P : ℝ) * (Q : ℝ)))
            = ((81 / 16 : ℝ) * h0 ^ 2 * ((P : ℝ) * (Q : ℝ)) ^ 2 * K ^ 4) *
              ((8 * ((u : ℝ) * (v : ℝ)) ^ 3 / ((P : ℝ) * (Q : ℝ)) ^ 3) * (4 * ((P : ℝ) * (Q : ℝ)))) := by ring
          _ ≤ ((81 / 16 : ℝ) * h0 ^ 2 * ((P : ℝ) * (Q : ℝ)) ^ 2 * K ^ 4) *
              ((r ^ 3) ^ 2 * ((P : ℝ) + (Q : ℝ)) ^ 2) := mul_le_mul_of_nonneg_left h1 hA
          _ = _ := by ring
      have hsimp : (81 / 16 : ℝ) * h0 ^ 2 * ((P : ℝ) * (Q : ℝ)) ^ 2 *
            (8 * ((u : ℝ) * (v : ℝ)) ^ 3 / ((P : ℝ) * (Q : ℝ)) ^ 3) *
            K ^ 4 * (4 * ((P : ℝ) * (Q : ℝ))) =
          162 * h0 ^ 2 * ((u : ℝ) * (v : ℝ)) ^ 3 * K ^ 4 := by
        field_simp [ne_of_gt hPQ]; ring
      rw [hsimp] at hstep1
      have h4a : (4 * a ^ 3) ^ 2 = 16 * a ^ 6 := by ring
      linarith
    exact le_of_sq_le_sq_nonneg (by positivity) hsq_rhs
  convert hgoal using 1
  dsimp only [c]; ring

/-- Lookup the rational constant `K` for each of the 9 primitive pairs with `u + v ≤ 5`. -/
noncomputable def pairK (u v : ℕ) : ℝ :=
  match u, v with
  | 1, 1 => 111 / 1000
  | 1, 2 => 43 / 1000
  | 2, 1 => 43 / 1000
  | 1, 3 => 9 / 500
  | 3, 1 => 9 / 500
  | 1, 4 => 1 / 200
  | 4, 1 => 1 / 200
  | 2, 3 => 1 / 250
  | 3, 2 => 1 / 250
  | _, _ => 0

def ninePairs : Finset (ℕ × ℕ) :=
  {(1, 1), (1, 2), (2, 1), (1, 3), (3, 1), (1, 4), (4, 1), (2, 3), (3, 2)}

lemma sum_ninePairs_K : ∑ p ∈ ninePairs, pairK p.1 p.2 = 251 / 1000 := by
  simp [ninePairs, pairK]; norm_num

lemma pairK_nonneg (p : ℕ × ℕ) : 0 ≤ pairK p.1 p.2 := by
  rcases p with ⟨u, v⟩
  unfold pairK
  split <;> norm_num

lemma edge_lagrange_bound {P Q u v m : ℕ} (hP : 39 ≤ P) (hQ : 39 ≤ Q)
    (hu : 0 < u) (hv : 0 < v) (hcop : Nat.Coprime u v) :
    let d := Real.sqrt ((((m * u : ℕ) : ℝ) / P) ^ 2 + (((m * v : ℕ) : ℝ) / Q) ^ 2)
    ((m : ℝ) / 2 - (1 / 12 : ℝ) * (1 - 1 / (P : ℝ) - 1 / (Q : ℝ)) * (P : ℝ) * (Q : ℝ) * d ^ 3) -
      (1 / 12 : ℝ) * ((m * u : ℕ) + (m * v : ℕ) : ℝ) ≤
      pairK u v * Real.sqrt ((P : ℝ) + (Q : ℝ)) := by
  intro d
  have h1 : (m : ℝ) / 2 - (1 / 12 : ℝ) * ((m * u : ℕ) + (m * v : ℕ) : ℝ) =
      (1 / 2 - (1 / 12 : ℝ) * ((u : ℝ) + (v : ℝ))) * (m : ℝ) := by
    push_cast; ring
  have hPQ_pos : (0 : ℝ) < (P : ℝ) * (Q : ℝ) := by positivity
  have hh0_le : (37 / 39 : ℝ) ≤ 1 - 1 / (P : ℝ) - 1 / (Q : ℝ) := by
    have hP39 : (39 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
    have hQ39 : (39 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
    have : 1 / (P : ℝ) ≤ 1 / 39 := one_div_le_one_div_of_le (by norm_num) hP39
    have : 1 / (Q : ℝ) ≤ 1 / 39 := one_div_le_one_div_of_le (by norm_num) hQ39
    linarith
  have hd3_nn : 0 ≤ d ^ 3 := by positivity
  by_cases huv : 6 ≤ u + v
  · have ha_le : 1 / 2 - (1 / 12 : ℝ) * ((u : ℝ) + (v : ℝ)) ≤ 0 := by
      have : (6 : ℝ) ≤ (u : ℝ) + (v : ℝ) := by exact_mod_cast huv
      linarith
    have hterm1 : (1 / 2 - (1 / 12 : ℝ) * ((u : ℝ) + (v : ℝ))) * (m : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg ha_le (by positivity)
    have hcap_nn : 0 ≤ (1 / 12 : ℝ) * (1 - 1 / (P : ℝ) - 1 / (Q : ℝ)) * (P : ℝ) * (Q : ℝ) * d ^ 3 := by
      have : (0 : ℝ) ≤ 1 - 1 / (P : ℝ) - 1 / (Q : ℝ) := by linarith
      positivity
    have hK_nn : 0 ≤ pairK u v * Real.sqrt ((P : ℝ) + (Q : ℝ)) :=
      mul_nonneg (pairK_nonneg (u, v)) (Real.sqrt_nonneg _)
    linarith
  · have hstep : ((m : ℝ) / 2 - (1 / 12 : ℝ) * (1 - 1 / (P : ℝ) - 1 / (Q : ℝ)) * (P : ℝ) * (Q : ℝ) * d ^ 3) -
        (1 / 12 : ℝ) * ((m * u : ℕ) + (m * v : ℕ) : ℝ) ≤
        (1 / 2 - (1 / 12 : ℝ) * ((u : ℝ) + (v : ℝ))) * (m : ℝ) -
          (1 / 12 : ℝ) * (37 / 39 : ℝ) * (P : ℝ) * (Q : ℝ) * d ^ 3 := by
      have hcap_le : (1 / 12 : ℝ) * (37 / 39 : ℝ) * ((P : ℝ) * (Q : ℝ) * d ^ 3) ≤
          (1 / 12 : ℝ) * (1 - 1 / (P : ℝ) - 1 / (Q : ℝ)) * ((P : ℝ) * (Q : ℝ) * d ^ 3) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hh0_le (by norm_num : (0 : ℝ) ≤ 1 / 12))
          (by positivity)
      linarith
    refine le_trans hstep ?_
    have hcases : (u = 1 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
        (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨ (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1) ∨
        (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) := by
      have h22 : ¬ (u = 2 ∧ v = 2) := by
        rintro ⟨rfl, rfl⟩; norm_num at hcop
      omega
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      · refine pair_cubic_bound (by omega) (by omega) (by omega) (by omega)
          (by norm_num) (by norm_num) (by simp [pairK]) ?_
        simp [pairK]; norm_num

/-- Case 2: `P ≤ Q < 2 * P` and `115 ≤ P + Q`! -/
lemma core_integer_case2 {P Q : ℕ} (hP : 2 ≤ P) (hPQ : P ≤ Q) (hQ2P : Q < 2 * P) (hsum : 115 ≤ P + Q) :
    16 * (countS P Q : ℝ) < Real.pi * ((P : ℝ) + (Q : ℝ) - 1) ^ 2 := by
  have hP39 : 39 ≤ P := by omega
  have hQ39 : 39 ≤ Q := by omega
  obtain ⟨hmaster, hdx_sum, hdy_sum, hpw⟩ := master_chain_bound hP (le_trans hP hPQ)
  set h := hCol P Q
  set es := buildEdges h P P 0 (Nat.zero_le P) le_rfl (fun z hz1 _ => by
    dsimp only [h]; rw [hCol_zero]; exact hCol_lt_Q (by omega) (by omega) hz1)
  let uv : ChainEdge h P → ℕ × ℕ := fun e =>
    let g := Nat.gcd (e.x₂ - e.x₁) (h e.x₁ - h e.x₂)
    ((e.x₂ - e.x₁) / g, (h e.x₁ - h e.x₂) / g)
  have hnodup : (es.map uv).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    refine hpw.imp (fun {e₁ e₂} hlt heq => ?_)
    set dx1 := e₁.x₂ - e₁.x₁
    set dy1 := h e₁.x₁ - h e₁.x₂
    set g1 := Nat.gcd dx1 dy1
    set dx2 := e₂.x₂ - e₂.x₁
    set dy2 := h e₂.x₁ - h e₂.x₂
    set g2 := Nat.gcd dx2 dy2
    have h1 : dx1 = g1 * (dx1 / g1) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left dx1 dy1)).symm
    have h2 : dy1 = g1 * (dy1 / g1) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right dx1 dy1)).symm
    have h3 : dx2 = g2 * (dx2 / g2) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left dx2 dy2)).symm
    have h4 : dy2 = g2 * (dy2 / g2) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right dx2 dy2)).symm
    have hu : dx1 / g1 = dx2 / g2 := congrArg Prod.fst heq
    have hv : dy1 / g1 = dy2 / g2 := congrArg Prod.snd heq
    have heq_mul : dy1 * dx2 = dy2 * dx1 := by
      calc dy1 * dx2 = (g1 * (dy1 / g1)) * (g2 * (dx2 / g2)) := by rw [← h2, ← h3]
        _ = (g1 * (dy2 / g2)) * (g2 * (dx2 / g2)) := by rw [hv]
        _ = (g2 * (dy2 / g2)) * (g1 * (dx2 / g2)) := by ring
        _ = (g2 * (dy2 / g2)) * (g1 * (dx1 / g1)) := by rw [hu]
        _ = dy2 * dx1 := by rw [← h4, ← h1]
    exact lt_irrefl _ (heq_mul ▸ hlt)
  have hlag_each : ∀ e ∈ es,
      ((Nat.gcd (e.x₂ - e.x₁) (h e.x₁ - h e.x₂) : ℝ) / 2 -
        (1 / 12 : ℝ) * (1 - 1 / (P : ℝ) - 1 / (Q : ℝ)) * (P : ℝ) * (Q : ℝ) *
          (Real.sqrt ((((e.x₂ - e.x₁ : ℕ) : ℝ) / P) ^ 2 + (((h e.x₁ - h e.x₂ : ℕ) : ℝ) / Q) ^ 2)) ^ 3) -
      (1 / 12 : ℝ) * (((e.x₂ - e.x₁ : ℕ) : ℝ) + ((h e.x₁ - h e.x₂ : ℕ) : ℝ)) ≤
      pairK (uv e).1 (uv e).2 * Real.sqrt ((P : ℝ) + (Q : ℝ)) := by
    intro e _
    set dx := e.x₂ - e.x₁
    set dy := h e.x₁ - h e.x₂
    set g := Nat.gcd dx dy
    have hdx : 0 < dx := by have := e.hx; omega
    have hdy : 0 < dy := by have := e.hy; omega
    have hg : 0 < g := Nat.gcd_pos_of_pos_left dy hdx
    have hu_eq : g * (dx / g) = dx := Nat.mul_div_cancel' (Nat.gcd_dvd_left dx dy)
    have hv_eq : g * (dy / g) = dy := Nat.mul_div_cancel' (Nat.gcd_dvd_right dx dy)
    have hu : 0 < dx / g := by nlinarith
    have hv : 0 < dy / g := by nlinarith
    have hcop : Nat.Coprime (dx / g) (dy / g) := Nat.coprime_div_gcd_div_gcd hg
    have hb := edge_lagrange_bound (P := P) (Q := Q) (u := dx / g) (v := dy / g) (m := g)
      hP39 hQ39 hu hv hcop
    dsimp only at hb
    rw [hu_eq, hv_eq] at hb
    exact hb
  have hsum_K : (es.map (fun e => pairK (uv e).1 (uv e).2)).sum ≤ 251 / 1000 := by
    have h1 : (es.map (fun e => pairK (uv e).1 (uv e).2)).sum =
        ((es.map uv).toFinset).sum (fun p => pairK p.1 p.2) := by
      rw [List.sum_toFinset _ hnodup, List.map_map]; rfl
    rw [h1, ← sum_ninePairs_K]
    have hzero : ∀ p : ℕ × ℕ, p ∉ ninePairs → pairK p.1 p.2 = 0 := by
      rintro ⟨u, v⟩ hp
      unfold pairK
      split <;> try rfl
      all_goals (exfalso; apply hp; simp_all [ninePairs])
    calc ∑ p ∈ (es.map uv).toFinset, pairK p.1 p.2
        = ∑ p ∈ (es.map uv).toFinset ∩ ninePairs, pairK p.1 p.2 := by
          symm
          apply Finset.sum_subset Finset.inter_subset_left
          intro p hp hnot
          exact hzero p (fun hmem => hnot (Finset.mem_inter.mpr ⟨hp, hmem⟩))
      _ ≤ ∑ p ∈ ninePairs, pairK p.1 p.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun p _ _ => pairK_nonneg p)
  have hsum_lag : (es.map (fun e =>
      (Nat.gcd (e.x₂ - e.x₁) (h e.x₁ - h e.x₂) : ℝ) / 2 -
        (1 / 12 : ℝ) * (1 - 1 / (P : ℝ) - 1 / (Q : ℝ)) * (P : ℝ) * (Q : ℝ) *
          (Real.sqrt ((((e.x₂ - e.x₁ : ℕ) : ℝ) / P) ^ 2 + (((h e.x₁ - h e.x₂ : ℕ) : ℝ) / Q) ^ 2)) ^ 3)).sum ≤
      (1 / 12 : ℝ) * ((P : ℝ) + (Q : ℝ)) + (251 / 1000 : ℝ) * Real.sqrt ((P : ℝ) + (Q : ℝ)) := by
    have hlist_le : ∀ (l : List (ChainEdge h P)) (f g : ChainEdge h P → ℝ),
        (∀ a ∈ l, f a ≤ g a) → (l.map f).sum ≤ (l.map g).sum := by
      intro l f g hle
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons]
        exact add_le_add (hle a (List.mem_cons_self ..)) (ih (fun x hx => hle x (List.mem_cons_of_mem _ hx)))
    have hlist_sub : ∀ (l : List (ChainEdge h P)) (f g : ChainEdge h P → ℝ),
        (l.map (fun a => f a - g a)).sum = (l.map f).sum - (l.map g).sum := by
      intro l f g
      induction l with
      | nil => simp
      | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    have hlist_mulr : ∀ (l : List (ChainEdge h P)) (f : ChainEdge h P → ℝ) (c : ℝ),
        (l.map (fun a => f a * c)).sum = (l.map f).sum * c := by
      intro l f c
      induction l with
      | nil => simp
      | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    have hstep := hlist_le es _ _ hlag_each
    rw [hlist_sub, hlist_mulr] at hstep
    have hdxdy : (es.map (fun e => (1 / 12 : ℝ) * (((e.x₂ - e.x₁ : ℕ) : ℝ) + ((h e.x₁ - h e.x₂ : ℕ) : ℝ)))).sum =
        (1 / 12 : ℝ) * ((P : ℝ) + (Q : ℝ)) := by
      have hdxR : ((es.map (fun e => (e.x₂ - e.x₁ : ℕ))).sum : ℝ) = (P : ℝ) := by exact_mod_cast hdx_sum
      have hdyR : ((es.map (fun e => (h e.x₁ - h e.x₂ : ℕ))).sum : ℝ) = (Q : ℝ) := by exact_mod_cast hdy_sum
      rw [← hdxR, ← hdyR]
      clear hmaster hdx_sum hdy_sum hlag_each hstep hsum_K hdxR hdyR
      induction es with
      | nil => simp
      | cons e t ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add]; linarith
    rw [hdxdy] at hstep
    have hK_mul : (es.map (fun e => pairK (uv e).1 (uv e).2)).sum * Real.sqrt ((P : ℝ) + (Q : ℝ)) ≤
        (251 / 1000 : ℝ) * Real.sqrt ((P : ℝ) + (Q : ℝ)) :=
      mul_le_mul_of_nonneg_right hsum_K (Real.sqrt_nonneg _)
    linarith
  set S : ℝ := (P : ℝ) + (Q : ℝ)
  have hS115 : (115 : ℝ) ≤ S := by dsimp only [S]; exact_mod_cast hsum
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hslope : (719 / 30000 : ℝ) < 1 / 2 - Real.pi / 8 - 1 / 12 := by linarith
  have hsqrt_lt : (251 / 1000 : ℝ) * Real.sqrt S < (719 / 30000 : ℝ) * S := by
    have hsq : ((251 / 1000 : ℝ) * Real.sqrt S) ^ 2 < ((719 / 30000 : ℝ) * S) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]
      nlinarith
    nlinarith [Real.sqrt_nonneg S]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hPQ_id : (Real.pi / 16) * (S - 1) ^ 2 - (Real.pi / 4) * (P : ℝ) * (Q : ℝ) =
      (Real.pi / 16) * ((Q : ℝ) - (P : ℝ)) ^ 2 - (Real.pi / 8) * S + Real.pi / 16 := by
    dsimp only [S]; ring
  have hdiff_nn : 0 ≤ (Real.pi / 16) * ((Q : ℝ) - (P : ℝ)) ^ 2 := by positivity
  have hstrict : (countS P Q : ℝ) < (Real.pi / 16) * (S - 1) ^ 2 := by nlinarith
  linarith

/-- Core Pure Integer Theorem: `16 * countS P Q < π * (P + Q - 1)^2` for ALL `P, Q ≥ 2`. -/
lemma core_integer_theorem_le {P Q : ℕ} (hP : 2 ≤ P) (hPQ : P ≤ Q) :
    16 * (countS P Q : ℝ) < Real.pi * ((P : ℝ) + (Q : ℝ) - 1) ^ 2 := by
  have hQ : 2 ≤ Q := le_trans hP hPQ
  by_cases hcase1 : 3927 * (2 * (P + Q)) < 10000 * Q + 3927 * ((Q - P) ^ 2 + 1)
  · have htrap := countS_le_trapezoid hP hQ
    have hpi_lt : Real.pi < 31416 / 10000 := by
      have := Real.pi_lt_d4; norm_num at this ⊢; linarith
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have h1R : (3927 : ℝ) * (2 * ((P : ℝ) + (Q : ℝ))) <
        10000 * (Q : ℝ) + 3927 * (((Q : ℝ) - (P : ℝ)) ^ 2 + 1) := by
      have hsub : ((Q - P : ℕ) : ℝ) = (Q : ℝ) - (P : ℝ) := Nat.cast_sub hPQ
      have hN : ((3927 * (2 * (P + Q)) : ℕ) : ℝ) < ((10000 * Q + 3927 * ((Q - P) ^ 2 + 1) : ℕ) : ℝ) := by
        exact_mod_cast hcase1
      push_cast at hN
      rw [hsub] at hN
      linarith
    have hkey : Real.pi * (2 * ((P : ℝ) + (Q : ℝ)) - ((Q : ℝ) - (P : ℝ)) ^ 2 - 1) < 8 * (Q : ℝ) := by
      by_cases hpos : 0 ≤ 2 * ((P : ℝ) + (Q : ℝ)) - ((Q : ℝ) - (P : ℝ)) ^ 2 - 1
      · calc Real.pi * (2 * ((P : ℝ) + (Q : ℝ)) - ((Q : ℝ) - (P : ℝ)) ^ 2 - 1)
            ≤ (31416 / 10000 : ℝ) * (2 * ((P : ℝ) + (Q : ℝ)) - ((Q : ℝ) - (P : ℝ)) ^ 2 - 1) :=
              mul_le_mul_of_nonneg_right (le_of_lt hpi_lt) hpos
          _ < 8 * (Q : ℝ) := by linarith
      · have hQpos : (0 : ℝ) < 8 * (Q : ℝ) := by positivity
        nlinarith
    have hid : 16 * ((Real.pi / 4) * (P : ℝ) * (Q : ℝ) - (Q : ℝ) / 2) -
        Real.pi * ((P : ℝ) + (Q : ℝ) - 1) ^ 2 =
        Real.pi * (2 * ((P : ℝ) + (Q : ℝ)) - ((Q : ℝ) - (P : ℝ)) ^ 2 - 1) - 8 * (Q : ℝ) := by ring
    linarith
  · have hQ2P : Q < 2 * P := by
      by_contra hge
      push Not at hge
      apply hcase1
      have h1 : P ≤ Q - P := by omega
      have h2 : P ^ 2 ≤ (Q - P) ^ 2 := Nat.pow_le_pow_left h1 2
      nlinarith
    by_cases hsum : 115 ≤ P + Q
    · exact core_integer_case2 hP hPQ hQ2P hsum
    · have hsm := small_pair_bound hP hPQ (by omega) hcase1
      have hsmR : (160000 : ℝ) * (countS P Q : ℝ) < 31415 * (((P + Q - 1 : ℕ) : ℝ)) ^ 2 := by
        exact_mod_cast hsm
      have hcast : ((P + Q - 1 : ℕ) : ℝ) = (P : ℝ) + (Q : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ P + Q), Nat.cast_add, Nat.cast_one]
      rw [hcast] at hsmR
      have hpi_gt : (31415 / 10000 : ℝ) < Real.pi := by
        have := Real.pi_gt_d4; norm_num at this ⊢; linarith
      have hpos : 0 < ((P : ℝ) + (Q : ℝ) - 1) ^ 2 := by
        have : (3 : ℝ) ≤ (P : ℝ) + (Q : ℝ) - 1 := by
          have : (4 : ℝ) ≤ (P : ℝ) + (Q : ℝ) := by exact_mod_cast (show 4 ≤ P + Q by omega)
          linarith
        positivity
      nlinarith

lemma core_integer_theorem {P Q : ℕ} (hP : 2 ≤ P) (hQ : 2 ≤ Q) :
    16 * (countS P Q : ℝ) < Real.pi * ((P : ℝ) + (Q : ℝ) - 1) ^ 2 := by
  by_cases hPQ : P ≤ Q
  · exact core_integer_theorem_le hP hPQ
  · rw [countS_comm (by omega) (by omega), add_comm (P : ℝ) (Q : ℝ)]
    exact core_integer_theorem_le hQ (by omega)

/-! ### Section 6: Eigenvalue Reduction and Main Theorem -/

lemma modeSet_finite (a b t : ℝ) (ha : 0 < a) (hb : 0 < b) (m : ℕ) :
    {z : ℕ × ℕ | m ≤ z.1 ∧ m ≤ z.2 ∧ modeEnergy a b z.1 z.2 ≤ t}.Finite := by
  have hpi : 0 < Real.pi := Real.pi_pos
  set B1 := Nat.floor (a * Real.sqrt (max t 0) / Real.pi) + 1
  set B2 := Nat.floor (b * Real.sqrt (max t 0) / Real.pi) + 1
  apply ((Finset.range B1 ×ˢ Finset.range B2 : Finset (ℕ × ℕ)).finite_toSet).subset
  intro z hz
  simp only [Set.mem_ofPred_eq] at hz
  simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
  have he := hz.2.2
  unfold modeEnergy at he
  have h1 : (Real.pi * (z.1 : ℝ) / a) ^ 2 ≤ max t 0 := by
    have : (Real.pi * (z.1 : ℝ) / a) ^ 2 ≤ t := by nlinarith [sq_nonneg (Real.pi * (z.2 : ℝ) / b)]
    exact le_trans this (le_max_left t 0)
  have h2 : (Real.pi * (z.2 : ℝ) / b) ^ 2 ≤ max t 0 := by
    have : (Real.pi * (z.2 : ℝ) / b) ^ 2 ≤ t := by nlinarith [sq_nonneg (Real.pi * (z.1 : ℝ) / a)]
    exact le_trans this (le_max_left t 0)
  have h1' : (z.1 : ℝ) ≤ a * Real.sqrt (max t 0) / Real.pi := by
    have hs : Real.pi * (z.1 : ℝ) / a ≤ Real.sqrt (max t 0) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.pi * (z.1 : ℝ) / a)]
      exact Real.sqrt_le_sqrt h1
    rw [le_div_iff₀ hpi]
    have := (div_le_iff₀ ha).mp hs
    linarith
  have h2' : (z.2 : ℝ) ≤ b * Real.sqrt (max t 0) / Real.pi := by
    have hs : Real.pi * (z.2 : ℝ) / b ≤ Real.sqrt (max t 0) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.pi * (z.2 : ℝ) / b)]
      exact Real.sqrt_le_sqrt h2
    rw [le_div_iff₀ hpi]
    have := (div_le_iff₀ hb).mp hs
    linarith
  constructor
  · have : (z.1 : ℝ) < (B1 : ℝ) := by
      dsimp only [B1]; push_cast
      exact lt_of_le_of_lt h1' (Nat.lt_floor_add_one _)
    exact_mod_cast this
  · have : (z.2 : ℝ) < (B2 : ℝ) := by
      dsimp only [B2]; push_cast
      exact lt_of_le_of_lt h2' (Nat.lt_floor_add_one _)
    exact_mod_cast this

lemma exists_kth_energy {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {k : ℕ} (hk : 0 < k) :
    ∃ t : ℝ, countModes a b 1 (· < ·) t < k ∧ k ≤ countModes a b 1 (· ≤ ·) t := by
  have hpi : 0 < Real.pi := Real.pi_pos
  set M := modeEnergy a b k 1
  have hM_ge : k ≤ countModes a b 1 (· ≤ ·) M := by
    unfold countModes
    let F : Finset (ℕ × ℕ) := (Finset.Icc 1 k).image (fun i => (i, 1))
    have hF_sub : (F : Set (ℕ × ℕ)) ⊆ {z : ℕ × ℕ | 1 ≤ z.1 ∧ 1 ≤ z.2 ∧ modeEnergy a b z.1 z.2 ≤ M} := by
      intro z hz
      simp only [F, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_Icc] at hz
      rcases hz with ⟨i, ⟨hi1, hik⟩, rfl⟩
      refine ⟨hi1, le_rfl, ?_⟩
      unfold M modeEnergy
      have hiR : (i : ℝ) ≤ (k : ℝ) := by exact_mod_cast hik
      have h1 : (Real.pi * (i : ℝ) / a) ^ 2 ≤ (Real.pi * (k : ℝ) / a) ^ 2 := by
        apply pow_le_pow_left₀ (by positivity)
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hiR (le_of_lt hpi)) (le_of_lt ha)
      linarith
    have hcard : F.card = k := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h), Nat.card_Icc]; omega
    calc k = F.card := hcard.symm
      _ = (F : Set (ℕ × ℕ)).ncard := (Set.ncard_coe_finset F).symm
      _ ≤ _ := Set.ncard_le_ncard hF_sub (modeSet_finite a b M ha hb 1)
  have hfin := modeSet_finite a b M ha hb 1
  let S_fin : Finset (ℕ × ℕ) := hfin.toFinset
  let E : Finset ℝ := (S_fin.image (fun z => modeEnergy a b z.1 z.2)).filter
    (fun e => k ≤ countModes a b 1 (· ≤ ·) e)
  have hM_in : M ∈ E := by
    simp only [E, Finset.mem_filter, Finset.mem_image]
    refine ⟨⟨(k, 1), ?_, rfl⟩, hM_ge⟩
    rw [Set.Finite.mem_toFinset]
    exact ⟨hk, le_rfl, le_rfl⟩
  let t := E.min' ⟨M, hM_in⟩
  have ht_mem : t ∈ E := Finset.min'_mem E ⟨M, hM_in⟩
  have ht_ge : k ≤ countModes a b 1 (· ≤ ·) t := (Finset.mem_filter.mp ht_mem).2
  have ht_le_M : t ≤ M := Finset.min'_le E M hM_in
  refine ⟨t, ?_, ht_ge⟩
  let Lset : Set (ℕ × ℕ) := {z : ℕ × ℕ | 1 ≤ z.1 ∧ 1 ≤ z.2 ∧ modeEnergy a b z.1 z.2 < t}
  have hLsub : Lset ⊆ {z : ℕ × ℕ | 1 ≤ z.1 ∧ 1 ≤ z.2 ∧ modeEnergy a b z.1 z.2 ≤ M} :=
    fun z hz => ⟨hz.1, hz.2.1, le_trans (le_of_lt hz.2.2) ht_le_M⟩
  have hLfin : Lset.Finite := hfin.subset hLsub
  by_cases hLempty : Lset = ∅
  · change Lset.ncard < k
    rw [hLempty, Set.ncard_empty]
    exact hk
  · have hLne : hLfin.toFinset.Nonempty := by
      rw [Set.Finite.toFinset_nonempty]
      exact Set.nonempty_iff_ne_empty.mpr hLempty
    let Elt : Finset ℝ := hLfin.toFinset.image (fun z => modeEnergy a b z.1 z.2)
    let t' := Elt.max' (hLne.image _)
    have ht'_mem : t' ∈ Elt := Finset.max'_mem Elt _
    simp only [Elt, Finset.mem_image, Set.Finite.mem_toFinset] at ht'_mem
    rcases ht'_mem with ⟨z', hz', hzt'⟩
    have ht'_lt : t' < t := by rw [← hzt']; exact hz'.2.2
    have hL_le : countModes a b 1 (· < ·) t ≤ countModes a b 1 (· ≤ ·) t' := by
      apply Set.ncard_le_ncard _ (modeSet_finite a b t' ha hb 1)
      intro z hz
      refine ⟨hz.1, hz.2.1, ?_⟩
      apply Finset.le_max' Elt
      simp only [Elt, Finset.mem_image, Set.Finite.mem_toFinset]
      exact ⟨z, hz, rfl⟩
    have ht'_not_in : t' ∉ E := fun hmem => not_lt_of_ge (Finset.min'_le E t' hmem) ht'_lt
    have ht'_in_img : t' ∈ S_fin.image (fun z => modeEnergy a b z.1 z.2) := by
      simp only [S_fin, Finset.mem_image, Set.Finite.mem_toFinset]
      exact ⟨z', hLsub hz', hzt'⟩
    have ht'_lt_k : countModes a b 1 (· ≤ ·) t' < k := by
      by_contra hge
      push Not at hge
      exact ht'_not_in (Finset.mem_filter.mpr ⟨ht'_in_img, hge⟩)
    exact lt_of_le_of_lt hL_le ht'_lt_k

lemma countModes_decomp {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) :
    countModes a b 0 (· ≤ ·) t =
      countModes a b 1 (· ≤ ·) t +
      Nat.floor (a * Real.sqrt t / Real.pi) +
      Nat.floor (b * Real.sqrt t / Real.pi) + 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  set A := a * Real.sqrt t / Real.pi
  set B := b * Real.sqrt t / Real.pi
  have hA_nn : 0 ≤ A := by positivity
  have hB_nn : 0 ≤ B := by positivity
  set S0 : Set (ℕ × ℕ) := {z : ℕ × ℕ | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ modeEnergy a b z.1 z.2 ≤ t}
  set S1 : Set (ℕ × ℕ) := {z : ℕ × ℕ | 1 ≤ z.1 ∧ 1 ≤ z.2 ∧ modeEnergy a b z.1 z.2 ≤ t}
  set Sx : Finset (ℕ × ℕ) := (Finset.Icc 1 (Nat.floor A)).image (fun i => (i, 0))
  set Sy : Finset (ℕ × ℕ) := (Finset.Icc 1 (Nat.floor B)).image (fun j => (0, j))
  set S00 : Finset (ℕ × ℕ) := {(0, 0)}
  have h1_iff : ∀ i : ℕ, modeEnergy a b i 0 ≤ t ↔ i ≤ Nat.floor A := by
    intro i
    unfold modeEnergy
    simp only [Nat.cast_zero, mul_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero]
    rw [Nat.le_floor_iff hA_nn]
    constructor
    · intro h
      have hs : Real.pi * (i : ℝ) / a ≤ Real.sqrt t := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.pi * (i : ℝ) / a)]
        exact Real.sqrt_le_sqrt h
      rw [le_div_iff₀ hpi]
      have := (div_le_iff₀ ha).mp hs
      linarith
    · intro h
      have hs : Real.pi * (i : ℝ) / a ≤ Real.sqrt t := by
        rw [div_le_iff₀ ha]
        have := (le_div_iff₀ hpi).mp h
        linarith
      calc (Real.pi * (i : ℝ) / a) ^ 2 ≤ (Real.sqrt t) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hs 2
        _ = t := Real.sq_sqrt ht
  have h2_iff : ∀ j : ℕ, modeEnergy a b 0 j ≤ t ↔ j ≤ Nat.floor B := by
    intro j
    unfold modeEnergy
    simp only [Nat.cast_zero, mul_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_add]
    rw [Nat.le_floor_iff hB_nn]
    constructor
    · intro h
      have hs : Real.pi * (j : ℝ) / b ≤ Real.sqrt t := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.pi * (j : ℝ) / b)]
        exact Real.sqrt_le_sqrt h
      rw [le_div_iff₀ hpi]
      have := (div_le_iff₀ hb).mp hs
      linarith
    · intro h
      have hs : Real.pi * (j : ℝ) / b ≤ Real.sqrt t := by
        rw [div_le_iff₀ hb]
        have := (le_div_iff₀ hpi).mp h
        linarith
      calc (Real.pi * (j : ℝ) / b) ^ 2 ≤ (Real.sqrt t) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hs 2
        _ = t := Real.sq_sqrt ht
  have hU : S0 = S1 ∪ ((Sx ∪ Sy ∪ S00 : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    ext ⟨i, j⟩
    simp only [S0, S1, Sx, Sy, S00, Set.mem_ofPred_eq, Set.mem_union, Finset.mem_coe,
      Finset.mem_union, Finset.mem_image, Finset.mem_Icc, Finset.mem_singleton, Prod.mk.injEq,
      Nat.zero_le, true_and]
    constructor
    · intro he
      by_cases hi : i = 0
      · subst hi
        by_cases hj : j = 0
        · subst hj; right; right; exact ⟨rfl, rfl⟩
        · right; left; right
          exact ⟨j, ⟨by omega, (h2_iff j).mp he⟩, rfl, rfl⟩
      · by_cases hj : j = 0
        · subst hj; right; left; left
          exact ⟨i, ⟨by omega, (h1_iff i).mp he⟩, rfl, rfl⟩
        · left; exact ⟨by omega, by omega, he⟩
    · rintro (⟨_, _, he⟩ | (⟨i', ⟨_, hi'⟩, rfl, rfl⟩ | ⟨j', ⟨_, hj'⟩, rfl, rfl⟩) | ⟨rfl, rfl⟩)
      · exact he
      · exact (h1_iff i').mpr hi'
      · exact (h2_iff j').mpr hj'
      · unfold modeEnergy; simp [ht]
  have hdisj : Disjoint S1 ((Sx ∪ Sy ∪ S00 : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    rw [Set.disjoint_left]
    intro ⟨i, j⟩ h1 h2
    simp only [S1, Set.mem_ofPred_eq] at h1
    simp only [Sx, Sy, S00, Finset.mem_coe, Finset.mem_union, Finset.mem_image, Finset.mem_Icc,
      Finset.mem_singleton, Prod.mk.injEq] at h2
    rcases h2 with (⟨_, _, _, rfl⟩ | ⟨_, _, rfl, _⟩) | ⟨rfl, _⟩ <;> omega
  have hcard_x : Sx.card = Nat.floor A := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h), Nat.card_Icc]; omega
  have hcard_y : Sy.card = Nat.floor B := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h), Nat.card_Icc]; omega
  have hdisj_xy : Disjoint Sx Sy := by
    rw [Finset.disjoint_left]
    intro ⟨i, j⟩ hx hy
    simp only [Sx, Sy, Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq] at hx hy
    rcases hx with ⟨i', ⟨hi', _⟩, rfl, rfl⟩
    rcases hy with ⟨j', ⟨_, _⟩, h0, _⟩
    omega
  have hdisj_xy0 : Disjoint (Sx ∪ Sy) S00 := by
    rw [Finset.disjoint_left]
    intro ⟨i, j⟩ hxy h0
    simp only [Sx, Sy, S00, Finset.mem_union, Finset.mem_image, Finset.mem_Icc,
      Finset.mem_singleton, Prod.mk.injEq] at hxy h0
    rcases h0 with ⟨rfl, rfl⟩
    rcases hxy with ⟨i', ⟨hi', _⟩, h1, _⟩ | ⟨j', ⟨hj', _⟩, _, h2⟩ <;> omega
  have hcard_rest : (Sx ∪ Sy ∪ S00).card = Nat.floor A + Nat.floor B + 1 := by
    rw [Finset.card_union_of_disjoint hdisj_xy0, Finset.card_union_of_disjoint hdisj_xy,
        hcard_x, hcard_y, Finset.card_singleton]
  change S0.ncard = S1.ncard + Nat.floor A + Nat.floor B + 1
  rw [hU, Set.ncard_union_eq hdisj (modeSet_finite a b t ha hb 1) (Finset.finite_toSet _),
      Set.ncard_coe_finset, hcard_rest]
  omega

lemma countModes_le_countS {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) :
    countModes a b 1 (· ≤ ·) t ≤
      countS (Nat.floor (a * Real.sqrt t / Real.pi) + 1)
             (Nat.floor (b * Real.sqrt t / Real.pi) + 1) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  set A := a * Real.sqrt t / Real.pi
  set B := b * Real.sqrt t / Real.pi
  set P := Nat.floor A + 1
  set Q := Nat.floor B + 1
  have hP : 0 < P := Nat.succ_pos _
  have hQ : 0 < Q := Nat.succ_pos _
  have hAP : A < (P : ℝ) := by dsimp only [P]; push_cast; exact Nat.lt_floor_add_one A
  have hBQ : B < (Q : ℝ) := by dsimp only [Q]; push_cast; exact Nat.lt_floor_add_one B
  have hA_nn : 0 ≤ A := by positivity
  have hB_nn : 0 ≤ B := by positivity
  rw [countS_eq_card_filter hP hQ, ← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard _ (Finset.finite_toSet _)
  intro ⟨i, j⟩ hz
  simp only [Set.mem_ofPred_eq] at hz
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]
  have he := hz.2.2
  unfold modeEnergy at he
  have h1 : (i : ℝ) ≤ A := by
    have hsq : (Real.pi * (i : ℝ) / a) ^ 2 ≤ t := by nlinarith [sq_nonneg (Real.pi * (j : ℝ) / b)]
    have hs : Real.pi * (i : ℝ) / a ≤ Real.sqrt t := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.pi * (i : ℝ) / a)]
      exact Real.sqrt_le_sqrt hsq
    rw [le_div_iff₀ hpi]
    have := (div_le_iff₀ ha).mp hs
    linarith
  have h2 : (j : ℝ) ≤ B := by
    have hsq : (Real.pi * (j : ℝ) / b) ^ 2 ≤ t := by nlinarith [sq_nonneg (Real.pi * (i : ℝ) / a)]
    have hs : Real.pi * (j : ℝ) / b ≤ Real.sqrt t := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.pi * (j : ℝ) / b)]
      exact Real.sqrt_le_sqrt hsq
    rw [le_div_iff₀ hpi]
    have := (div_le_iff₀ hb).mp hs
    linarith
  have hiP : i < P := by exact_mod_cast (lt_of_le_of_lt h1 hAP)
  have hjQ : j < Q := by exact_mod_cast (lt_of_le_of_lt h2 hBQ)
  refine ⟨⟨⟨hz.1, hiP⟩, ⟨hz.2.1, hjQ⟩⟩, ?_⟩
  by_cases ht0 : t = 0
  · subst ht0
    have : 0 < (Real.pi * (i : ℝ) / a) ^ 2 := by
      have : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hz.1
      positivity
    linarith [sq_nonneg (Real.pi * (j : ℝ) / b)]
  · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    have hA_pos : 0 < A := by positivity
    have hB_pos : 0 < B := by positivity
    have hdiv_le : ((i : ℝ) / A) ^ 2 + ((j : ℝ) / B) ^ 2 ≤ 1 := by
      have h1' : ((i : ℝ) / A) ^ 2 = (Real.pi * (i : ℝ) / a) ^ 2 / t := by
        dsimp only [A]
        rw [div_pow, div_pow, div_pow, mul_pow, Real.sq_sqrt ht]
        field_simp [ne_of_gt ha, ne_of_gt hpi, ne_of_gt ht_pos]
      have h2' : ((j : ℝ) / B) ^ 2 = (Real.pi * (j : ℝ) / b) ^ 2 / t := by
        dsimp only [B]
        rw [div_pow, div_pow, div_pow, mul_pow, Real.sq_sqrt ht]
        field_simp [ne_of_gt hb, ne_of_gt hpi, ne_of_gt ht_pos]
      rw [h1', h2', ← add_div, div_le_one ht_pos]
      exact he
    have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (show 0 < i by omega)
    have hstrict1 : ((i : ℝ) / P) ^ 2 < ((i : ℝ) / A) ^ 2 := by
      apply pow_lt_pow_left₀ _ (by positivity) (by norm_num)
      exact div_lt_div_of_pos_left hi_pos hA_pos hAP
    have hle2 : ((j : ℝ) / Q) ^ 2 ≤ ((j : ℝ) / B) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity)
      exact div_le_div_of_nonneg_left (by positivity) hB_pos (le_of_lt hBQ)
    have hlt1 : ((i : ℝ) / P) ^ 2 + ((j : ℝ) / Q) ^ 2 < 1 := by linarith
    have hR : (Q : ℝ) ^ 2 * (i : ℝ) ^ 2 + (P : ℝ) ^ 2 * (j : ℝ) ^ 2 < (P : ℝ) ^ 2 * (Q : ℝ) ^ 2 := by
      have hP2Q2 : (0 : ℝ) < (P : ℝ) ^ 2 * (Q : ℝ) ^ 2 := by positivity
      have := mul_lt_mul_of_pos_right hlt1 hP2Q2
      have hlhs : (((i : ℝ) / P) ^ 2 + ((j : ℝ) / Q) ^ 2) * ((P : ℝ) ^ 2 * (Q : ℝ) ^ 2) =
          (Q : ℝ) ^ 2 * (i : ℝ) ^ 2 + (P : ℝ) ^ 2 * (j : ℝ) ^ 2 := by
        field_simp [show (P : ℝ) ≠ 0 by positivity, show (Q : ℝ) ≠ 0 by positivity]
      linarith
    exact_mod_cast hR

end OMA.Proof_arxiv_2405_18079

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_18079.main := by
  intro a b ha hb k hk
  obtain ⟨t, hlt, hge⟩ := OMA.Proof_arxiv_2405_18079.exists_kth_energy ha hb hk
  refine ⟨t, hlt, hge, ?_⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  have hN1_pos : 0 < OMA.S_arxiv_2405_18079.countModes a b 1 (· ≤ ·) t := lt_of_lt_of_le hk hge
  have hne : {z : ℕ × ℕ | 1 ≤ z.1 ∧ 1 ≤ z.2 ∧ OMA.S_arxiv_2405_18079.modeEnergy a b z.1 z.2 ≤ t}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    unfold OMA.S_arxiv_2405_18079.countModes at hN1_pos
    rw [hemp, Set.ncard_empty] at hN1_pos
    omega
  rcases hne with ⟨⟨i₀, j₀⟩, hi₀, hj₀, he₀⟩
  unfold OMA.S_arxiv_2405_18079.modeEnergy at he₀
  have ht_pos : 0 < t := by
    have : (1 : ℝ) ≤ (i₀ : ℝ) := by exact_mod_cast hi₀
    have : 0 < (Real.pi * (i₀ : ℝ) / a) ^ 2 := by positivity
    nlinarith [sq_nonneg (Real.pi * (j₀ : ℝ) / b)]
  have ht_nn : 0 ≤ t := le_of_lt ht_pos
  set A := a * Real.sqrt t / Real.pi
  set B := b * Real.sqrt t / Real.pi
  have hA_gt1 : 1 < A := by
    have h1 : (Real.pi / a) ^ 2 < t := by
      have hi1 : (1 : ℝ) ≤ (i₀ : ℝ) := by exact_mod_cast hi₀
      have hj1 : (1 : ℝ) ≤ (j₀ : ℝ) := by exact_mod_cast hj₀
      have hpi_a : (Real.pi / a) ^ 2 ≤ (Real.pi * (i₀ : ℝ) / a) ^ 2 := by
        apply pow_le_pow_left₀ (by positivity)
        have : Real.pi ≤ Real.pi * (i₀ : ℝ) := by nlinarith
        exact div_le_div_of_nonneg_right this (le_of_lt ha)
      have hpi_b : 0 < (Real.pi * (j₀ : ℝ) / b) ^ 2 := by positivity
      linarith
    have h2 : Real.pi / a < Real.sqrt t := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.pi / a)]
      exact Real.sqrt_lt_sqrt (by positivity) h1
    rw [one_lt_div hpi]
    have := (div_lt_iff₀ ha).mp h2
    linarith
  have hB_gt1 : 1 < B := by
    have h1 : (Real.pi / b) ^ 2 < t := by
      have hi1 : (1 : ℝ) ≤ (i₀ : ℝ) := by exact_mod_cast hi₀
      have hj1 : (1 : ℝ) ≤ (j₀ : ℝ) := by exact_mod_cast hj₀
      have hpi_b : (Real.pi / b) ^ 2 ≤ (Real.pi * (j₀ : ℝ) / b) ^ 2 := by
        apply pow_le_pow_left₀ (by positivity)
        have : Real.pi ≤ Real.pi * (j₀ : ℝ) := by nlinarith
        exact div_le_div_of_nonneg_right this (le_of_lt hb)
      have hpi_a : 0 < (Real.pi * (i₀ : ℝ) / a) ^ 2 := by positivity
      linarith
    have h2 : Real.pi / b < Real.sqrt t := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.pi / b)]
      exact Real.sqrt_lt_sqrt (by positivity) h1
    rw [one_lt_div hpi]
    have := (div_lt_iff₀ hb).mp h2
    linarith
  have hflA : 1 ≤ Nat.floor A := (Nat.le_floor_iff (by positivity)).mpr (by push_cast; linarith)
  have hflB : 1 ≤ Nat.floor B := (Nat.le_floor_iff (by positivity)).mpr (by push_cast; linarith)
  set P := Nat.floor A + 1
  set Q := Nat.floor B + 1
  have hP2 : 2 ≤ P := by omega
  have hQ2 : 2 ≤ Q := by omega
  have hdecomp := OMA.Proof_arxiv_2405_18079.countModes_decomp ha hb ht_nn
  have hleS := OMA.Proof_arxiv_2405_18079.countModes_le_countS ha hb ht_nn
  have hcore := OMA.Proof_arxiv_2405_18079.core_integer_theorem hP2 hQ2
  have hk_leS : (k : ℝ) ≤ (OMA.Proof_arxiv_2405_18079.countS P Q : ℝ) := by
    exact_mod_cast (le_trans hge hleS)
  have hfl_lt : Nat.floor (4 * Real.sqrt ((k : ℝ) / Real.pi)) < P + Q - 1 := by
    rw [Nat.floor_lt (by positivity)]
    have hcast : ((P + Q - 1 : ℕ) : ℝ) = (P : ℝ) + (Q : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ P + Q), Nat.cast_add, Nat.cast_one]
    rw [hcast]
    have hsq : (4 * Real.sqrt ((k : ℝ) / Real.pi)) ^ 2 < ((P : ℝ) + (Q : ℝ) - 1) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have h16 : 16 * (k : ℝ) < Real.pi * ((P : ℝ) + (Q : ℝ) - 1) ^ 2 := by linarith
      rw [show (4 : ℝ) ^ 2 * ((k : ℝ) / Real.pi) = 16 * (k : ℝ) / Real.pi by ring]
      exact (div_lt_iff₀ hpi).mpr (by linarith)
    have hnn1 : 0 ≤ 4 * Real.sqrt ((k : ℝ) / Real.pi) := by positivity
    have hnn2 : 0 ≤ (P : ℝ) + (Q : ℝ) - 1 := by
      have : (4 : ℝ) ≤ (P : ℝ) + (Q : ℝ) := by exact_mod_cast (show 4 ≤ P + Q by omega)
      linarith
    nlinarith
  have hPQ_sub : P + Q - 1 = Nat.floor A + Nat.floor B + 1 := by dsimp only [P, Q]; omega
  have hfl_le : Nat.floor (4 * Real.sqrt ((k : ℝ) / Real.pi)) ≤ Nat.floor A + Nat.floor B := by omega
  change OMA.S_arxiv_2405_18079.countModes a b 0 (· ≤ ·) t =
      OMA.S_arxiv_2405_18079.countModes a b 1 (· ≤ ·) t + Nat.floor A + Nat.floor B + 1 at hdecomp
  omega

