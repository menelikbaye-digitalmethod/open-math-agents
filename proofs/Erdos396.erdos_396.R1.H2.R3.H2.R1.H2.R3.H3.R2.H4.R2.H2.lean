import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R3_H3_R2_H4_R2
import Mathlib

/-!
# Step H2 of Erdos396.erdos_396.R1.H2.R3.H2.R1.H2.R3.H3.R2.H4.R2

Take `b` to be all bad `m ∈ [1, X]` for the primes `p ≤ 2 ^ T`. For one prime:
* at most `X / p ^ (3T) ≤ X / 2 ^ (3T)` of them have `p ^ (3T) ∣ m`;
* the others have at most `j = 3 T w - 1` big digits among the lowest `N = 128 w T`. Slicing by the
  lowest digit gives the Chernoff-type bound `F_N(j) 64^N ≤ 64^j (63 s + p)^N` for the residues below
  `p ^ N` (`s ≤ 3p/4` small digits), and `t ↦ (t / p^N, t % p^N)` gives at most `2 X F_N(j) / p^N` such
  `m`. Since `64^3 · 193^128 · 2^34 ≤ 256^128`, this is at most `2 X / 2^(34 w T)`.
Summing over `p ≤ 2^T` and multiplying by `P = 2^T` gives `P · #b ≤ X` for `T ≥ 2`.
-/

open Finset

/-- Number of base-`p` digits among the lowest `L` that are at least `p / 2` (i.e. `p ≤ 2 d`). -/
def dzBig (p L c : ℕ) : ℕ := ((range L).filter (fun i => p ≤ 2 * ((c / p ^ i) % p))).card

theorem dzBig_succ (p L c : ℕ) :
    dzBig p (L + 1) c = dzBig p L (c / p) + (if p ≤ 2 * (c % p) then 1 else 0) := by
  unfold dzBig
  rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ']
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [Nat.div_div_eq_div_mul, ← pow_succ']
  · simp

def dzSmall (p : ℕ) : ℕ := ((range p).filter (fun d => 2 * d < p)).card

theorem dzSmall_lt (p : ℕ) (hp : 2 ≤ p) : dzSmall p < p := by
  unfold dzSmall
  calc ((range p).filter (fun d => 2 * d < p)).card < (range p).card := by
        apply Finset.card_lt_card
        rw [Finset.filter_ssubset]
        exact ⟨p - 1, Finset.mem_range.mpr (by omega), by omega⟩
    _ = p := Finset.card_range p

theorem dzSmall_pos (p : ℕ) (hp : 2 ≤ p) : 0 < dzSmall p := by
  unfold dzSmall
  apply Finset.card_pos.mpr
  exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩⟩

/-- Small digits: `2 * dzSmall p ≤ p + 1`. -/
theorem dzSmall_le (p : ℕ) : 2 * dzSmall p ≤ p + 1 := by
  unfold dzSmall
  have h : ((range p).filter (fun c => 2 * c < p)) ⊆ range ((p + 1) / 2) := by
    intro c hc
    rw [mem_filter, mem_range] at hc
    rw [mem_range]
    omega
  have := card_le_card h
  rw [card_range] at this
  omega

/-- Digit `r` of `n % p ^ L` agrees with digit `r` of `n` when `r < L`. -/
theorem fk_digit_mod (p n L r : ℕ) (hr : r < L) : n % p ^ L / p ^ r % p = n / p ^ r % p := by
  have hL : p ^ L = p ^ r * p ^ (L - r) := by
    rw [← pow_add]; congr 1; omega
  rw [hL, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))]


/-- Chernoff-type count: the residues below `p ^ N` with at most `j` big digits satisfy
`F · 64 ^ N ≤ 64 ^ j (63 s + p) ^ N`, where `s` is the number of small digits. -/
theorem ch_count (p : ℕ) (hp : 2 ≤ p) : ∀ N j : ℕ,
    ((range (p ^ N)).filter (fun c => dzBig p N c ≤ j)).card * 64 ^ N ≤
      64 ^ j * (63 * dzSmall p + p) ^ N := by
  intro N
  induction N with
  | zero =>
    intro j
    simp only [pow_zero, mul_one]
    calc ((range 1).filter (fun c => dzBig p 0 c ≤ j)).card ≤ (range 1).card :=
          card_le_card (filter_subset _ _)
      _ = 1 := card_range 1
      _ ≤ 64 ^ j := Nat.one_le_pow _ _ (by norm_num)
  | succ N ih =>
    intro j
    set s := dzSmall p with hs
    have hsp : s ≤ p := by
      have := dzSmall_le p
      omega
    have hcover : (range (p ^ (N + 1))).filter (fun c => dzBig p (N + 1) c ≤ j) ⊆
        (range p).biUnion (fun d => ((range (p ^ N)).filter
          (fun q => dzBig p N q + (if p ≤ 2 * d then 1 else 0) ≤ j)).image (fun q => p * q + d)) := by
      intro c hc
      rw [mem_filter, mem_range] at hc
      rw [mem_biUnion]
      refine ⟨c % p, mem_range.mpr (Nat.mod_lt c (by omega)), ?_⟩
      rw [mem_image]
      refine ⟨c / p, ?_, Nat.div_add_mod c p⟩
      rw [mem_filter, mem_range]
      refine ⟨?_, ?_⟩
      · rw [Nat.div_lt_iff_lt_mul (by omega), ← pow_succ]
        exact hc.1
      · rw [← dzBig_succ]
        exact hc.2
    set A := ((range (p ^ N)).filter (fun q => dzBig p N q ≤ j)).card with hA
    set Bv := (if j = 0 then 0 else ((range (p ^ N)).filter (fun q => dzBig p N q ≤ j - 1)).card)
      with hBv
    have hslice : ∀ d ∈ range p, ((range (p ^ N)).filter
        (fun q => dzBig p N q + (if p ≤ 2 * d then 1 else 0) ≤ j)).card ≤
        (if 2 * d < p then A else Bv) := by
      intro d _
      by_cases hd : 2 * d < p
      · rw [if_pos hd, if_neg (by omega)]
        simp [hA]
      · rw [if_neg hd, if_pos (by omega)]
        by_cases hj : j = 0
        · rw [hBv, if_pos hj]
          apply le_of_eq
          rw [card_eq_zero, filter_eq_empty_iff]
          intro q _
          omega
        · rw [hBv, if_neg hj]
          apply card_le_card
          intro q hq
          rw [mem_filter] at hq ⊢
          exact ⟨hq.1, by omega⟩
    have hsum : ∑ d ∈ range p, (if 2 * d < p then A else Bv) = s * A + (p - s) * Bv := by
      rw [sum_ite, sum_const, sum_const, smul_eq_mul, smul_eq_mul]
      have h1 : ((range p).filter (fun d => 2 * d < p)).card = s := rfl
      have h2 : ((range p).filter (fun d => ¬ 2 * d < p)).card = p - s := by
        have := card_filter_add_card_filter_not (s := range p) (fun d => 2 * d < p)
        rw [card_range, h1] at this
        omega
      rw [h1, h2]
    have hF : ((range (p ^ (N + 1))).filter (fun c => dzBig p (N + 1) c ≤ j)).card ≤
        s * A + (p - s) * Bv := by
      calc ((range (p ^ (N + 1))).filter (fun c => dzBig p (N + 1) c ≤ j)).card
          ≤ ((range p).biUnion (fun d => ((range (p ^ N)).filter
            (fun q => dzBig p N q + (if p ≤ 2 * d then 1 else 0) ≤ j)).image
              (fun q => p * q + d))).card := card_le_card hcover
        _ ≤ ∑ d ∈ range p, (((range (p ^ N)).filter
            (fun q => dzBig p N q + (if p ≤ 2 * d then 1 else 0) ≤ j)).image
              (fun q => p * q + d)).card := card_biUnion_le
        _ ≤ ∑ d ∈ range p, ((range (p ^ N)).filter
            (fun q => dzBig p N q + (if p ≤ 2 * d then 1 else 0) ≤ j)).card :=
              sum_le_sum (fun d _ => card_image_le)
        _ ≤ ∑ d ∈ range p, (if 2 * d < p then A else Bv) := sum_le_sum hslice
        _ = s * A + (p - s) * Bv := hsum
    have hA' : A * 64 ^ N ≤ 64 ^ j * (63 * s + p) ^ N := ih j
    set Y := 63 * s + p with hY
    have hgoal : (s * A + (p - s) * Bv) * 64 ^ (N + 1) ≤ 64 ^ j * Y ^ (N + 1) := by
      by_cases hj : j = 0
      · have hB0 : Bv = 0 := by rw [hBv, if_pos hj]
        rw [hB0, mul_zero, add_zero]
        subst hj
        calc s * A * 64 ^ (N + 1) = (64 * s) * (A * 64 ^ N) := by ring
          _ ≤ Y * (64 ^ 0 * Y ^ N) := Nat.mul_le_mul (by omega) hA'
          _ = 64 ^ 0 * Y ^ (N + 1) := by ring
      · have hBv' : Bv * 64 ^ N ≤ 64 ^ (j - 1) * Y ^ N := by
          rw [hBv, if_neg hj]
          exact ih (j - 1)
        have h64 : 64 ^ j = 64 * 64 ^ (j - 1) := by
          rw [← pow_succ']
          congr 1
          omega
        calc (s * A + (p - s) * Bv) * 64 ^ (N + 1)
            = 64 * s * (A * 64 ^ N) + 64 * (p - s) * (Bv * 64 ^ N) := by ring
          _ ≤ 64 * s * (64 ^ j * Y ^ N) + 64 * (p - s) * (64 ^ (j - 1) * Y ^ N) :=
              Nat.add_le_add (Nat.mul_le_mul_left _ hA') (Nat.mul_le_mul_left _ hBv')
          _ = 64 ^ (j - 1) * Y ^ N * (64 * 64 * s + 64 * (p - s)) := by rw [h64]; ring
          _ = 64 ^ (j - 1) * Y ^ N * (64 * Y) := by
              congr 1
              rw [hY]
              have : 64 * 64 * s + 64 * (p - s) = 64 * (63 * s + p) := by
                have hps : p - s + s = p := Nat.sub_add_cancel hsp
                nlinarith [hps]
              exact this
          _ = 64 ^ j * Y ^ (N + 1) := by rw [h64]; ring
    calc ((range (p ^ (N + 1))).filter (fun c => dzBig p (N + 1) c ≤ j)).card * 64 ^ (N + 1)
        ≤ (s * A + (p - s) * Bv) * 64 ^ (N + 1) := Nat.mul_le_mul_right _ hF
      _ ≤ 64 ^ j * Y ^ (N + 1) := hgoal

/-- Counting `m ∈ [1, X]` with at most `j` big digits below `N`, by blocks of `p ^ N`. -/
theorem ch_block (p N j X : ℕ) (hp : 2 ≤ p) (hpX : p ^ N ≤ X) :
    ((Icc 1 X).filter (fun m => dzBig p N m ≤ j)).card * p ^ N ≤
      2 * X * ((range (p ^ N)).filter (fun c => dzBig p N c ≤ j)).card := by
  set q := p ^ N with hq
  have hq0 : 0 < q := pow_pos (by omega) _
  have hdig : ∀ y, dzBig p N (y % q) = dzBig p N y := by
    intro y
    unfold dzBig
    congr 1
    apply Finset.filter_congr
    intro i hi
    rw [mem_range] at hi
    rw [hq, fk_digit_mod p y N i hi]
  have hinj : ((Icc 1 X).filter (fun m => dzBig p N m ≤ j)).card ≤
      (range (X / q + 1) ×ˢ (range q).filter (fun c => dzBig p N c ≤ j)).card := by
    apply card_le_card_of_injOn (fun m => (m / q, m % q))
    · intro m hm
      rw [mem_coe, mem_filter, mem_Icc] at hm
      rw [mem_coe, mem_product, mem_range, mem_filter, mem_range]
      refine ⟨?_, Nat.mod_lt _ hq0, ?_⟩
      · have : m / q ≤ X / q := Nat.div_le_div_right hm.1.2
        show m / q < X / q + 1
        omega
      · show dzBig p N (m % q) ≤ j
        rw [hdig]
        exact hm.2
    · intro a _ b _ h
      simp only [Prod.mk.injEq] at h
      have h1 := Nat.div_add_mod a q
      have h2 := Nat.div_add_mod b q
      rw [h.1, h.2] at h1
      exact h1.symm.trans h2
  rw [card_product, card_range] at hinj
  have hXq : (X / q + 1) * q ≤ 2 * X := by
    have := Nat.div_mul_le_self X q
    rw [add_mul, one_mul]
    omega
  calc ((Icc 1 X).filter (fun m => dzBig p N m ≤ j)).card * q
      ≤ (X / q + 1) * ((range q).filter (fun c => dzBig p N c ≤ j)).card * q :=
        Nat.mul_le_mul_right _ hinj
    _ = (X / q + 1) * q * ((range q).filter (fun c => dzBig p N c ≤ j)).card := by ring
    _ ≤ 2 * X * ((range q).filter (fun c => dzBig p N c ≤ j)).card := Nat.mul_le_mul_right _ hXq

/-- Multiples of `q` in `[1, X]`. -/
theorem ch_mult (q X : ℕ) (_hq : 0 < q) : ((Icc 1 X).filter (fun m => q ∣ m)).card * q ≤ X := by
  have h1 : ((Icc 1 X).filter (fun m => q ∣ m)).card ≤ ((range X).filter (fun e => q ∣ e + 1)).card := by
    apply card_le_card_of_injOn (fun m => m - 1)
    · intro m hm
      rw [mem_coe, mem_filter, mem_Icc] at hm
      rw [mem_coe, mem_filter, mem_range]
      refine ⟨show m - 1 < X by omega, ?_⟩
      show q ∣ m - 1 + 1
      have e : m - 1 + 1 = m := by omega
      rw [e]
      exact hm.2
    · intro a ha b hb h
      rw [mem_coe, mem_filter, mem_Icc] at ha hb
      have h' : a - 1 = b - 1 := h
      omega
  rw [Nat.card_multiples] at h1
  calc ((Icc 1 X).filter (fun m => q ∣ m)).card * q ≤ X / q * q := Nat.mul_le_mul_right _ h1
    _ ≤ X := Nat.div_mul_le_self X q

/-- One prime: the bad `m ∈ [1, X]` number at most `X / 2^(3T) + 2 X / 2^(34 w T)`. -/
theorem ch_perPrime (p w T : ℕ) (hp : 2 ≤ p) (_hw : 0 < w) (hpT : p ≤ 2 ^ T) :
    (((Icc 1 (2 ^ (128 * w * T ^ 2))).filter (fun m => p ^ (3 * T) ∣ m ∨
      ((range (128 * w * T)).filter fun d => p ≤ 2 * ((m / p ^ d) % p)).card < (3 * T) * w)).card : ℚ)
      ≤ (2 ^ (128 * w * T ^ 2) : ℚ) / 2 ^ (3 * T) + 2 * (2 ^ (128 * w * T ^ 2) : ℚ) / 2 ^ (34 * w * T) := by
  set X := 2 ^ (128 * w * T ^ 2) with hX
  set N := 128 * w * T with hN
  set j := 3 * T * w - 1 with hj
  set D1 := (Icc 1 X).filter (fun m => p ^ (3 * T) ∣ m) with hD1
  set D2 := (Icc 1 X).filter (fun m => dzBig p N m ≤ j) with hD2
  have hsub : (Icc 1 X).filter (fun m => p ^ (3 * T) ∣ m ∨
      ((range (128 * w * T)).filter fun d => p ≤ 2 * ((m / p ^ d) % p)).card < (3 * T) * w) ⊆
      D1 ∪ D2 := by
    intro m hm
    rw [mem_filter] at hm
    rw [mem_union]
    rcases hm.2 with h | h
    · left
      rw [hD1, mem_filter]
      exact ⟨hm.1, h⟩
    · right
      rw [hD2, mem_filter]
      refine ⟨hm.1, ?_⟩
      show ((range (128 * w * T)).filter (fun i => p ≤ 2 * ((m / p ^ i) % p))).card ≤ j
      rw [hj]
      omega
  have hpN : p ^ N ≤ X := by
    rw [hX, hN]
    calc p ^ (128 * w * T) ≤ (2 ^ T) ^ (128 * w * T) := Nat.pow_le_pow_left hpT _
      _ = 2 ^ (128 * w * T ^ 2) := by rw [← pow_mul]; congr 1; ring
  -- the multiples
  have h1 : D1.card * 2 ^ (3 * T) ≤ X := by
    have := ch_mult (p ^ (3 * T)) X (pow_pos (by omega) _)
    calc D1.card * 2 ^ (3 * T) ≤ D1.card * p ^ (3 * T) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp _)
      _ ≤ X := this
  -- few big digits
  have h2 : D2.card * 2 ^ (34 * w * T) ≤ 2 * X := by
    have hb := ch_block p N j X hp hpN
    have hc := ch_count p hp N j
    have hs : 4 * dzSmall p ≤ 3 * p := by have := dzSmall_le p; omega
    have hY : 4 * (63 * dzSmall p + p) ≤ 193 * p := by omega
    have hYN : (63 * dzSmall p + p) ^ N * 4 ^ N ≤ 193 ^ N * p ^ N := by
      rw [← mul_pow, ← mul_pow]
      exact Nat.pow_le_pow_left (by linarith) N
    set K := w * T with hK
    have eN : N = 128 * K := by rw [hN, hK]; ring
    have e34 : 34 * w * T = 34 * K := by rw [hK]; ring
    have hjle : j ≤ 3 * K := by
      have e3 : 3 * T * w = 3 * K := by rw [hK]; ring
      rw [hj, e3]
      omega
    have hnum : 64 ^ 3 * 193 ^ 128 * 2 ^ 34 ≤ 256 ^ 128 := by norm_num
    have hconst : 64 ^ j * 193 ^ N * 2 ^ (34 * w * T) ≤ 256 ^ N := by
      rw [e34, eN]
      calc 64 ^ j * 193 ^ (128 * K) * 2 ^ (34 * K)
          ≤ 64 ^ (3 * K) * 193 ^ (128 * K) * 2 ^ (34 * K) := by
            apply Nat.mul_le_mul_right
            apply Nat.mul_le_mul_right
            exact Nat.pow_le_pow_right (by norm_num) hjle
        _ = (64 ^ 3 * 193 ^ 128 * 2 ^ 34) ^ K := by
            rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
        _ ≤ (256 ^ 128) ^ K := Nat.pow_le_pow_left hnum _
        _ = 256 ^ (128 * K) := by rw [← pow_mul]
    have hp0 : 0 < p ^ N := pow_pos (by omega) _
    -- D2 * p^N * 64^N * 4^N ≤ 2X * 64^j * 193^N * p^N
    have hmain : D2.card * p ^ N * 256 ^ N ≤ 2 * X * (64 ^ j * 193 ^ N) * p ^ N := by
      have e256 : (256 : ℕ) ^ N = 64 ^ N * 4 ^ N := by rw [← mul_pow]; norm_num
      calc D2.card * p ^ N * 256 ^ N
          ≤ 2 * X * ((range (p ^ N)).filter (fun c => dzBig p N c ≤ j)).card * 256 ^ N :=
            Nat.mul_le_mul_right _ hb
        _ = 2 * X * (((range (p ^ N)).filter (fun c => dzBig p N c ≤ j)).card * 64 ^ N) * 4 ^ N := by
            rw [e256]; ring
        _ ≤ 2 * X * (64 ^ j * (63 * dzSmall p + p) ^ N) * 4 ^ N := by
            apply Nat.mul_le_mul_right
            exact Nat.mul_le_mul_left _ hc
        _ = 2 * X * 64 ^ j * ((63 * dzSmall p + p) ^ N * 4 ^ N) := by ring
        _ ≤ 2 * X * 64 ^ j * (193 ^ N * p ^ N) := Nat.mul_le_mul_left _ hYN
        _ = 2 * X * (64 ^ j * 193 ^ N) * p ^ N := by ring
    have hmain' : D2.card * 256 ^ N ≤ 2 * X * (64 ^ j * 193 ^ N) := by
      have : D2.card * 256 ^ N * p ^ N ≤ 2 * X * (64 ^ j * 193 ^ N) * p ^ N := by
        calc D2.card * 256 ^ N * p ^ N = D2.card * p ^ N * 256 ^ N := by ring
          _ ≤ _ := hmain
      exact Nat.le_of_mul_le_mul_right this hp0
    have h256 : 0 < 256 ^ N := by positivity
    have : D2.card * 2 ^ (34 * w * T) * 256 ^ N ≤ 2 * X * 256 ^ N := by
      calc D2.card * 2 ^ (34 * w * T) * 256 ^ N = (D2.card * 256 ^ N) * 2 ^ (34 * w * T) := by ring
        _ ≤ (2 * X * (64 ^ j * 193 ^ N)) * 2 ^ (34 * w * T) := Nat.mul_le_mul_right _ hmain'
        _ = 2 * X * (64 ^ j * 193 ^ N * 2 ^ (34 * w * T)) := by ring
        _ ≤ 2 * X * 256 ^ N := Nat.mul_le_mul_left _ hconst
    exact Nat.le_of_mul_le_mul_right this h256
  have hc := le_trans (card_le_card hsub) (card_union_le D1 D2)
  have hXQ : (0 : ℚ) < 2 ^ (3 * T) := by positivity
  have hXQ2 : (0 : ℚ) < 2 ^ (34 * w * T) := by positivity
  have h1Q : (D1.card : ℚ) ≤ (X : ℚ) / 2 ^ (3 * T) := by
    rw [le_div_iff₀ hXQ]
    exact_mod_cast h1
  have h2Q : (D2.card : ℚ) ≤ 2 * (X : ℚ) / 2 ^ (34 * w * T) := by
    rw [le_div_iff₀ hXQ2]
    exact_mod_cast h2
  have hcQ : (((Icc 1 X).filter (fun m => p ^ (3 * T) ∣ m ∨
      ((range (128 * w * T)).filter fun d => p ≤ 2 * ((m / p ^ d) % p)).card < (3 * T) * w)).card : ℚ)
      ≤ (D1.card : ℚ) + D2.card := by exact_mod_cast hc
  have hXcast : ((X : ℕ) : ℚ) = (2 : ℚ) ^ (128 * w * T ^ 2) := by rw [hX]; push_cast; ring
  rw [hXcast] at h1Q h2Q
  linarith

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R3_H3_R2_H4_R2.H2 := by
  intro w hw
  refine ⟨2, fun T hT => ?_⟩
  intro X P
  set Bset := (range (2 ^ T + 1)).biUnion (fun p => (Icc 1 X).filter (fun m => p.Prime ∧
    (p ^ (3 * T) ∣ m ∨ ((range (128 * w * T)).filter fun d => p ≤ 2 * ((m / p ^ d) % p)).card <
      (3 * T) * w))) with hBset
  refine ⟨Bset, ?_, ?_⟩
  · -- the counting bound
    have hterm : ∀ p ∈ range (2 ^ T + 1), (((Icc 1 X).filter (fun m => p.Prime ∧
        (p ^ (3 * T) ∣ m ∨ ((range (128 * w * T)).filter fun d => p ≤ 2 * ((m / p ^ d) % p)).card <
          (3 * T) * w))).card : ℚ) ≤
        (2 ^ (128 * w * T ^ 2) : ℚ) / 2 ^ (3 * T) + 2 * (2 ^ (128 * w * T ^ 2) : ℚ) / 2 ^ (34 * w * T) := by
      intro p hp
      by_cases pp : p.Prime
      · have hpT : p ≤ 2 ^ T := by have := mem_range.mp hp; omega
        refine le_trans ?_ (ch_perPrime p w T pp.two_le hw hpT)
        exact_mod_cast card_le_card (fun m hm => by
          rw [mem_filter] at hm ⊢
          exact ⟨hm.1, hm.2.2⟩)
      · have h0 : ((Icc 1 X).filter (fun m => p.Prime ∧
            (p ^ (3 * T) ∣ m ∨ ((range (128 * w * T)).filter fun d => p ≤ 2 * ((m / p ^ d) % p)).card <
              (3 * T) * w))) = ∅ := by
          rw [filter_eq_empty_iff]
          intro m _ h
          exact pp h.1
        rw [h0, card_empty, Nat.cast_zero]
        positivity
    have hcardQ : (Bset.card : ℚ) ≤ (2 ^ T + 1) *
        ((2 ^ (128 * w * T ^ 2) : ℚ) / 2 ^ (3 * T) + 2 * (2 ^ (128 * w * T ^ 2) : ℚ) / 2 ^ (34 * w * T)) := by
      have h1 := card_biUnion_le (s := range (2 ^ T + 1)) (t := fun p => (Icc 1 X).filter (fun m => p.Prime ∧
        (p ^ (3 * T) ∣ m ∨ ((range (128 * w * T)).filter fun d => p ≤ 2 * ((m / p ^ d) % p)).card <
          (3 * T) * w)))
      have h2 : (Bset.card : ℚ) ≤ ∑ p ∈ range (2 ^ T + 1), (((Icc 1 X).filter (fun m => p.Prime ∧
          (p ^ (3 * T) ∣ m ∨ ((range (128 * w * T)).filter fun d => p ≤ 2 * ((m / p ^ d) % p)).card <
            (3 * T) * w))).card : ℚ) := by
        rw [hBset]
        exact_mod_cast h1
      calc (Bset.card : ℚ) ≤ _ := h2
        _ ≤ ∑ p ∈ range (2 ^ T + 1), ((2 ^ (128 * w * T ^ 2) : ℚ) / 2 ^ (3 * T) +
              2 * (2 ^ (128 * w * T ^ 2) : ℚ) / 2 ^ (34 * w * T)) := sum_le_sum hterm
        _ = (2 ^ T + 1) * ((2 ^ (128 * w * T ^ 2) : ℚ) / 2 ^ (3 * T) +
              2 * (2 ^ (128 * w * T ^ 2) : ℚ) / 2 ^ (34 * w * T)) := by
            rw [sum_const, card_range, nsmul_eq_mul]
            push_cast
            ring
    -- (2^T)(2^T + 1)(Y/2^(3T) + 2Y/2^(34wT)) ≤ Y
    have hT2 : 2 ≤ T := hT
    set Y : ℚ := (2 : ℚ) ^ (128 * w * T ^ 2) with hY
    have hYpos : (0 : ℚ) < Y := by positivity
    have hpow1 : (2 : ℚ) ^ T * (2 ^ T + 1) ≤ 2 ^ (2 * T + 1) := by
      have : (1 : ℚ) ≤ 2 ^ T := one_le_pow₀ (by norm_num)
      have e : (2 : ℚ) ^ (2 * T + 1) = 2 * (2 ^ T * 2 ^ T) := by rw [pow_succ, ← pow_add]; ring_nf
      rw [e]
      nlinarith
    have hA1 : (2 : ℚ) ^ (2 * T + 1) / 2 ^ (3 * T) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have e : (2 : ℚ) ^ (3 * T) = 2 ^ (2 * T + 1) * 2 ^ (T - 1) := by
        rw [← pow_add]; congr 1; omega
      rw [e]
      have : (2 : ℚ) ≤ 2 ^ (T - 1) := by
        calc (2 : ℚ) = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ (T - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith [show (0 : ℚ) < 2 ^ (2 * T + 1) by positivity]
    have hA2 : (2 : ℚ) ^ (2 * T + 1) * 2 / 2 ^ (34 * w * T) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have hle : 2 * T + 3 ≤ 34 * w * T := by nlinarith
      have e : (2 : ℚ) ^ (34 * w * T) = 2 ^ (2 * T + 3) * 2 ^ (34 * w * T - (2 * T + 3)) := by
        rw [← pow_add]; congr 1; omega
      rw [e]
      have : (1 : ℚ) ≤ 2 ^ (34 * w * T - (2 * T + 3)) := one_le_pow₀ (by norm_num)
      have e2 : (2 : ℚ) ^ (2 * T + 3) = 2 ^ (2 * T + 1) * 4 := by
        rw [show 2 * T + 3 = (2 * T + 1) + 2 by ring, pow_add]; norm_num
      rw [e2]
      nlinarith [show (0 : ℚ) < 2 ^ (2 * T + 1) by positivity]
    have hfin : ((2 : ℚ) ^ T) * (Bset.card : ℚ) ≤ Y := by
      calc ((2 : ℚ) ^ T) * (Bset.card : ℚ)
          ≤ (2 ^ T) * ((2 ^ T + 1) * (Y / 2 ^ (3 * T) + 2 * Y / 2 ^ (34 * w * T))) :=
            mul_le_mul_of_nonneg_left hcardQ (by positivity)
        _ = ((2 ^ T) * (2 ^ T + 1)) * (Y / 2 ^ (3 * T) + 2 * Y / 2 ^ (34 * w * T)) := by ring
        _ ≤ (2 ^ (2 * T + 1)) * (Y / 2 ^ (3 * T) + 2 * Y / 2 ^ (34 * w * T)) :=
            mul_le_mul_of_nonneg_right hpow1 (by positivity)
        _ = Y * (2 ^ (2 * T + 1) / 2 ^ (3 * T)) + Y * (2 ^ (2 * T + 1) * 2 / 2 ^ (34 * w * T)) := by
            ring
        _ ≤ Y * (1 / 2) + Y * (1 / 2) := by
            apply add_le_add
            · exact mul_le_mul_of_nonneg_left hA1 hYpos.le
            · exact mul_le_mul_of_nonneg_left hA2 hYpos.le
        _ = Y := by ring
    have hfin' : ((2 ^ T * Bset.card : ℕ) : ℚ) ≤ ((2 ^ (128 * w * T ^ 2) : ℕ) : ℚ) := by
      push_cast
      rw [hY] at hfin
      exact hfin
    exact_mod_cast hfin'
  · intro m hm hmX p pp hpP hcond
    rw [hBset, mem_biUnion]
    refine ⟨p, mem_range.mpr (by omega), ?_⟩
    rw [mem_filter, mem_Icc]
    exact ⟨⟨hm, hmX⟩, pp, hcond⟩

