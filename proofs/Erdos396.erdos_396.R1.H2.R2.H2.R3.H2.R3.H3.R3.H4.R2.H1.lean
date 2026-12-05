import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R3_H4_R2
import Mathlib

/-!
# Step Erdos396.erdos_396.R1.H2.R2.H2.R3.H2.R3.H3.R3.H4.R2.H1

For fixed `L` and `C > 0`, the integers `m < X` at which some prime `p ∣ C` divides the central binomial
coefficient `C(2m, m)` to a lower power than twice the block `(m + 1) ⋯ (m + L)` are polynomially sparse:
their number `T` satisfies `T ^ (d + 1) ≤ X ^ d` for a fixed `d` and all large `X`.

Proof. Fix a prime `p ∣ C` and write `p ^ (n - 1) ≤ X < p ^ n`, `u = n / (12 L)`.
* By Kummer's theorem (`Nat.factorization_choose`) the valuation of `C(2m, m)` is at least `F p n m`, the number
  of `i < n` with `p ^ (i + 1) ≤ 2 (m % p ^ (i + 1))` (`F_le_carries`).
* If no `m + i` (`1 ≤ i ≤ L`) is divisible by `p ^ u`, the block has valuation at most `L u` (`desc_fact`), so a
  bad `m` has `F p n m < 2 L u`; otherwise `m` lies in one of `L` residue classes modulo `p ^ u` (`bad_card`).
* A Chernoff bound on the base-`p` digits, proved by induction on the leading digit (`chernoff`), gives
  `#{m < p ^ n : F p n m < s} * 2 ^ n ≤ 2 ^ s * (p + (p + 1) / 2) ^ n` (`few_carries`), and
  `3 (p + (p + 1) / 2) ≤ 5 p`, `8 * 5 ^ 12 ≤ 6 ^ 12` turn this into a saving of `2 ^ u` (`prime_bound`).
* Since `X < p ^ n ≤ 2 ^ (12 L p (u + 1))`, the saving is a fixed power of `X` (`prime_power_bound`); the union
  over the primes of `C` and the choice `d = 24 L C` finish the proof (`key`).
-/

open Finset

namespace OMA396

/-- The number of positions `i < n` at which `m + m` has a carry in base `p` visible from `m % p ^ (i + 1)`. -/
def F (p n m : ℕ) : ℕ := ((range n).filter (fun i => p ^ (i + 1) ≤ 2 * (m % p ^ (i + 1)))).card

/-- The integers `m < X` at which `p` divides the central binomial coefficient less than twice the block. -/
abbrev bad (p L X : ℕ) : Finset ℕ :=
  (range X).filter (fun m => m.centralBinom.factorization p < 2 * ((m + L).descFactorial L).factorization p)

lemma F_le (p n m : ℕ) : F p n m ≤ n := by
  unfold F
  exact (card_filter_le _ _).trans (card_range n).le

lemma sum_range_mul_block (g : ℕ → ℕ) (a b : ℕ) :
    ∑ m ∈ range (a * b), g m = ∑ d ∈ range b, ∑ x ∈ range a, g (a * d + x) := by
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

lemma F_succ (p n d x : ℕ) (hd : d < p) (hx : x < p ^ n) :
    F p n x + (if p ≤ 2 * d then 1 else 0) ≤ F p (n + 1) (p ^ n * d + x) := by
  unfold F
  have hcongr : (range n).filter (fun i => p ^ (i + 1) ≤ 2 * ((p ^ n * d + x) % p ^ (i + 1)))
      = (range n).filter (fun i => p ^ (i + 1) ≤ 2 * (x % p ^ (i + 1))) := by
    apply filter_congr
    intro i hi
    have hi' : i + 1 ≤ n := mem_range.mp hi
    obtain ⟨c, hc⟩ : p ^ (i + 1) ∣ p ^ n * d := Dvd.dvd.mul_right (pow_dvd_pow p hi') d
    rw [hc, Nat.mul_add_mod]
  rw [Finset.range_add_one, filter_insert, hcongr]
  by_cases h : p ≤ 2 * d
  · have hlt : p ^ n * d + x < p ^ (n + 1) := by
      calc p ^ n * d + x < p ^ n * d + p ^ n := by omega
        _ = p ^ n * (d + 1) := by ring
        _ ≤ p ^ n * p := Nat.mul_le_mul_left _ hd
        _ = p ^ (n + 1) := by rw [pow_succ]
    have hpred : p ^ (n + 1) ≤ 2 * ((p ^ n * d + x) % p ^ (n + 1)) := by
      rw [Nat.mod_eq_of_lt hlt, pow_succ]
      calc p ^ n * p ≤ p ^ n * (2 * d) := Nat.mul_le_mul_left _ h
        _ ≤ 2 * (p ^ n * d + x) := by nlinarith
    rw [if_pos hpred, if_pos h, card_insert_of_notMem (by simp)]
  · rw [if_neg h, add_zero]
    split_ifs
    · exact card_le_card (subset_insert _ _)
    · exact le_rfl

lemma weight (p : ℕ) : ∑ d ∈ range p, (if p ≤ 2 * d then 1 else 2) ≤ p + (p + 1) / 2 := by
  have h : ∀ d ∈ range p, (if p ≤ 2 * d then 1 else 2) = 1 + (if 2 * d < p then 1 else 0) := by
    intro d _
    split_ifs <;> omega
  rw [sum_congr rfl h, sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_one, ← card_filter]
  have hs : (range p).filter (fun d => 2 * d < p) ⊆ range ((p + 1) / 2) := by
    intro d hd
    rw [mem_filter] at hd
    rw [mem_range]
    omega
  have hc := card_le_card hs
  rw [card_range] at hc
  omega

lemma chernoff (p : ℕ) (n : ℕ) :
    ∑ m ∈ range (p ^ n), 2 ^ (n - F p n m) ≤ (p + (p + 1) / 2) ^ n := by
  induction n with
  | zero => simp [F]
  | succ n ih =>
    rw [pow_succ, sum_range_mul_block]
    have hterm : ∀ d ∈ range p, ∑ x ∈ range (p ^ n), 2 ^ (n + 1 - F p (n + 1) (p ^ n * d + x))
        ≤ (if p ≤ 2 * d then 1 else 2) * ∑ x ∈ range (p ^ n), 2 ^ (n - F p n x) := by
      intro d hd
      rw [mul_sum]
      apply sum_le_sum
      intro x hx
      have h := F_succ p n d x (mem_range.mp hd) (mem_range.mp hx)
      have hF := F_le p n x
      by_cases h2 : p ≤ 2 * d
      · rw [if_pos h2] at h ⊢
        rw [one_mul]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      · rw [if_neg h2] at h ⊢
        calc 2 ^ (n + 1 - F p (n + 1) (p ^ n * d + x)) ≤ 2 ^ (n - F p n x + 1) :=
              Nat.pow_le_pow_right (by norm_num) (by omega)
          _ = 2 * 2 ^ (n - F p n x) := by rw [pow_succ]; ring
    calc ∑ d ∈ range p, ∑ x ∈ range (p ^ n), 2 ^ (n + 1 - F p (n + 1) (p ^ n * d + x))
        ≤ ∑ d ∈ range p, (if p ≤ 2 * d then 1 else 2) * ∑ x ∈ range (p ^ n), 2 ^ (n - F p n x) :=
          sum_le_sum hterm
      _ = (∑ d ∈ range p, (if p ≤ 2 * d then 1 else 2)) * ∑ x ∈ range (p ^ n), 2 ^ (n - F p n x) := by
          rw [sum_mul]
      _ ≤ (p + (p + 1) / 2) * (p + (p + 1) / 2) ^ n := Nat.mul_le_mul (weight p) ih
      _ = (p + (p + 1) / 2) ^ (n + 1) := by rw [pow_succ]; ring

lemma few_carries (p n s : ℕ) :
    ((range (p ^ n)).filter (fun m => F p n m < s)).card * 2 ^ n ≤ 2 ^ s * (p + (p + 1) / 2) ^ n := by
  calc ((range (p ^ n)).filter (fun m => F p n m < s)).card * 2 ^ n
      = ∑ _m ∈ (range (p ^ n)).filter (fun m => F p n m < s), 2 ^ n := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ m ∈ (range (p ^ n)).filter (fun m => F p n m < s), 2 ^ s * 2 ^ (n - F p n m) := by
        apply sum_le_sum
        intro m hm
        have h1 := (mem_filter.mp hm).2
        have h2 := F_le p n m
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
    _ ≤ ∑ m ∈ range (p ^ n), 2 ^ s * 2 ^ (n - F p n m) := sum_le_sum_of_subset (filter_subset _ _)
    _ = 2 ^ s * ∑ m ∈ range (p ^ n), 2 ^ (n - F p n m) := by rw [mul_sum]
    _ ≤ 2 ^ s * (p + (p + 1) / 2) ^ n := Nat.mul_le_mul_left _ (chernoff p n)

lemma F_le_carries (p : ℕ) (hp : p.Prime) (n m : ℕ) : F p n m ≤ m.centralBinom.factorization p := by
  rw [Nat.centralBinom_eq_two_mul_choose,
    Nat.factorization_choose hp (by omega : m ≤ 2 * m)
      (lt_max_of_lt_right (Nat.lt_succ_self _) : Nat.log p (2 * m) < max (n + 1) (Nat.log p (2 * m) + 1))]
  unfold F
  refine card_le_card_of_injOn (fun i => i + 1) ?_ ?_
  · intro i hi
    have hi' := mem_filter.mp (mem_coe.mp hi)
    have hlt : i < n := mem_range.mp hi'.1
    have h2 : 2 * m - m = m := by omega
    have h3 := hi'.2
    show i + 1 ∈ ((Ico 1 (max (n + 1) (Nat.log p (2 * m) + 1))).filter
      (fun i => p ^ i ≤ m % p ^ i + (2 * m - m) % p ^ i) : Set ℕ)
    refine mem_coe.mpr (mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, lt_max_of_lt_left (by omega)⟩, ?_⟩)
    rw [h2]
    omega
  · intro a _ b _ h
    simpa using h

lemma desc_fact (p m t : ℕ) : ∀ L, (∀ i, 1 ≤ i → i ≤ L → (m + i).factorization p < t) →
    ((m + L).descFactorial L).factorization p ≤ L * t := by
  intro L
  induction L with
  | zero => intro _; simp
  | succ L ih =>
    intro h
    have h1 := h (L + 1) (by omega) le_rfl
    have h2 := ih (fun i hi1 hi2 => h i hi1 (by omega))
    have hne : (m + L).descFactorial L ≠ 0 := by
      rw [Ne, Nat.descFactorial_eq_zero_iff_lt]
      omega
    rw [← add_assoc] at h1 ⊢
    rw [Nat.succ_descFactorial_succ, Nat.factorization_mul (by omega) hne, Finsupp.coe_add, Pi.add_apply,
      Nat.succ_mul]
    omega

lemma mult_count (q X L i : ℕ) (hi1 : 1 ≤ i) (hiL : i ≤ L) :
    ((range X).filter (fun m => q ∣ m + i)).card ≤ (X + L) / q := by
  rw [← Nat.Ioc_filter_dvd_card_eq_div]
  refine card_le_card_of_injOn (fun m => m + i) ?_ ?_
  · intro m hm
    have hm' := mem_filter.mp (mem_coe.mp hm)
    have hlt : m < X := mem_range.mp hm'.1
    show m + i ∈ ((Ioc 0 (X + L)).filter (fun x => q ∣ x) : Set ℕ)
    exact mem_coe.mpr (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, hm'.2⟩)
  · intro a _ b _ h
    simpa using h

lemma bad_card (p : ℕ) (hp : p.Prime) (L X n t : ℕ) (hX : X ≤ p ^ n) :
    (bad p L X).card ≤ L * ((X + L) / p ^ t) + ((range (p ^ n)).filter (fun m => F p n m < 2 * (L * t))).card := by
  have hsub : bad p L X ⊆ ((Icc 1 L).biUnion (fun i => (range X).filter (fun m => p ^ t ∣ m + i))) ∪
      ((range (p ^ n)).filter (fun m => F p n m < 2 * (L * t))) := by
    intro m hm
    rw [mem_filter, mem_range] at hm
    rw [mem_union]
    by_cases h : ∃ i, 1 ≤ i ∧ i ≤ L ∧ p ^ t ∣ m + i
    · left
      obtain ⟨i, h1, h2, h3⟩ := h
      rw [mem_biUnion]
      exact ⟨i, mem_Icc.mpr ⟨h1, h2⟩, mem_filter.mpr ⟨mem_range.mpr hm.1, h3⟩⟩
    · right
      rw [mem_filter, mem_range]
      refine ⟨lt_of_lt_of_le hm.1 hX, ?_⟩
      have hD := desc_fact p m t L (fun i h1 h2 => by
        by_contra hc
        exact h ⟨i, h1, h2, (hp.pow_dvd_iff_le_factorization (by omega)).mpr (not_lt.mp hc)⟩)
      have hC := F_le_carries p hp n m
      have := hm.2
      omega
  calc (bad p L X).card ≤ _ := card_le_card hsub
    _ ≤ ((Icc 1 L).biUnion (fun i => (range X).filter (fun m => p ^ t ∣ m + i))).card +
        ((range (p ^ n)).filter (fun m => F p n m < 2 * (L * t))).card := card_union_le _ _
    _ ≤ L * ((X + L) / p ^ t) + ((range (p ^ n)).filter (fun m => F p n m < 2 * (L * t))).card := by
        apply Nat.add_le_add_right
        calc ((Icc 1 L).biUnion (fun i => (range X).filter (fun m => p ^ t ∣ m + i))).card
            ≤ ∑ i ∈ Icc 1 L, ((range X).filter (fun m => p ^ t ∣ m + i)).card := card_biUnion_le
          _ ≤ ∑ _i ∈ Icc 1 L, (X + L) / p ^ t :=
              sum_le_sum (fun i hi => mult_count _ _ _ _ (mem_Icc.mp hi).1 (mem_Icc.mp hi).2)
          _ = L * ((X + L) / p ^ t) := by simp

lemma num_ineq (u v L n : ℕ) (huv : u ≤ v) (hLu : L * u ≤ v) (hv : 12 * v ≤ n) :
    2 ^ u * (4 ^ (L * u) * 5 ^ n) ≤ 6 ^ n := by
  have h5 : 5 ^ n = (5 ^ 12) ^ v * 5 ^ (n - 12 * v) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  have h6 : 6 ^ n = (6 ^ 12) ^ v * 6 ^ (n - 12 * v) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  have h8 : (2 : ℕ) ^ v * 4 ^ v * (5 ^ 12) ^ v ≤ (6 ^ 12) ^ v := by
    rw [← mul_pow, ← mul_pow]
    exact Nat.pow_le_pow_left (by norm_num) v
  calc 2 ^ u * (4 ^ (L * u) * 5 ^ n) ≤ 2 ^ v * (4 ^ v * 5 ^ n) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) huv)
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hLu))
    _ = 2 ^ v * 4 ^ v * (5 ^ 12) ^ v * 5 ^ (n - 12 * v) := by rw [h5]; ring
    _ ≤ (6 ^ 12) ^ v * 6 ^ (n - 12 * v) :=
        Nat.mul_le_mul h8 (Nat.pow_le_pow_left (by norm_num) _)
    _ = 6 ^ n := h6.symm

lemma prime_bound (p : ℕ) (hp : p.Prime) (L X : ℕ) (hL : 1 ≤ L) (hX : L ≤ X) :
    (bad p L X).card * 2 ^ ((Nat.log p X + 1) / (12 * L)) ≤ (2 * L + p) * X := by
  set n := Nat.log p X + 1 with hn
  set u := n / (12 * L) with hu
  have hp2 := hp.two_le
  have hX0 : X ≠ 0 := by omega
  have hXn : X ≤ p ^ n := (Nat.lt_pow_succ_log_self hp.one_lt X).le
  have hpn : p ^ n ≤ p * X := by
    rw [hn, pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self p hX0)
  have hb := bad_card p hp L X n u hXn
  have h1 : L * ((X + L) / p ^ u) * 2 ^ u ≤ 2 * L * X := by
    calc L * ((X + L) / p ^ u) * 2 ^ u ≤ L * ((X + L) / p ^ u) * p ^ u :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp2 u)
      _ = L * ((X + L) / p ^ u * p ^ u) := by ring
      _ ≤ L * (X + L) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
      _ ≤ L * (2 * X) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * L * X := by ring
  have hLu : L * u ≤ n / 12 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    calc L * u * 12 = 12 * L * (n / (12 * L)) := by rw [hu]; ring
      _ ≤ n := Nat.mul_div_le n (12 * L)
  have huv : u ≤ n / 12 := le_trans (Nat.le_mul_of_pos_left u hL) hLu
  have hn12 : 12 * (n / 12) ≤ n := Nat.mul_div_le n 12
  have hkey := num_ineq u (n / 12) L n huv hLu hn12
  have hfew := few_carries p n (2 * (L * u))
  have h3w : 3 * (p + (p + 1) / 2) ≤ 5 * p := by omega
  have hK : 0 < 4 ^ (L * u) * 5 ^ n := by positivity
  have h2 : ((range (p ^ n)).filter (fun m => F p n m < 2 * (L * u))).card * 2 ^ u ≤ p * X := by
    apply Nat.le_of_mul_le_mul_right _ hK
    calc ((range (p ^ n)).filter (fun m => F p n m < 2 * (L * u))).card * 2 ^ u * (4 ^ (L * u) * 5 ^ n)
        = ((range (p ^ n)).filter (fun m => F p n m < 2 * (L * u))).card * (2 ^ u * (4 ^ (L * u) * 5 ^ n)) := by ring
      _ ≤ ((range (p ^ n)).filter (fun m => F p n m < 2 * (L * u))).card * 6 ^ n := Nat.mul_le_mul_left _ hkey
      _ = ((range (p ^ n)).filter (fun m => F p n m < 2 * (L * u))).card * 2 ^ n * 3 ^ n := by
          rw [show (6 : ℕ) = 2 * 3 by norm_num, mul_pow]; ring
      _ ≤ 2 ^ (2 * (L * u)) * (p + (p + 1) / 2) ^ n * 3 ^ n := Nat.mul_le_mul_right _ hfew
      _ = 4 ^ (L * u) * (3 * (p + (p + 1) / 2)) ^ n := by
          rw [pow_mul, mul_pow]; norm_num; ring
      _ ≤ 4 ^ (L * u) * (5 * p) ^ n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3w n)
      _ = 4 ^ (L * u) * 5 ^ n * p ^ n := by rw [mul_pow]; ring
      _ ≤ 4 ^ (L * u) * 5 ^ n * (p * X) := Nat.mul_le_mul_left _ hpn
      _ = p * X * (4 ^ (L * u) * 5 ^ n) := by ring
  calc (bad p L X).card * 2 ^ u
      ≤ (L * ((X + L) / p ^ u) + ((range (p ^ n)).filter (fun m => F p n m < 2 * (L * u))).card) * 2 ^ u :=
        Nat.mul_le_mul_right _ hb
    _ = L * ((X + L) / p ^ u) * 2 ^ u + ((range (p ^ n)).filter (fun m => F p n m < 2 * (L * u))).card * 2 ^ u := by
        ring
    _ ≤ 2 * L * X + p * X := Nat.add_le_add h1 h2
    _ = (2 * L + p) * X := by ring

lemma prime_power_bound (p : ℕ) (hp : p.Prime) (L X : ℕ) (hL : 1 ≤ L) (hX : L ≤ X) :
    (bad p L X).card ^ (12 * L * p) * X ≤ (2 * (2 * L + p)) ^ (12 * L * p) * X ^ (12 * L * p) := by
  have h := prime_bound p hp L X hL hX
  set n := Nat.log p X + 1 with hn
  set u := n / (12 * L) with hu
  have hXn : X ≤ p ^ n := (Nat.lt_pow_succ_log_self hp.one_lt X).le
  have hnu : n ≤ 12 * L * (u + 1) := (Nat.lt_mul_div_succ n (by omega : 0 < 12 * L)).le
  have hX2 : X ≤ (2 ^ (u + 1)) ^ (12 * L * p) := by
    calc X ≤ p ^ n := hXn
      _ ≤ (2 ^ p) ^ n := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le n
      _ = 2 ^ (p * n) := by rw [← pow_mul]
      _ ≤ 2 ^ ((u + 1) * (12 * L * p)) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
      _ = (2 ^ (u + 1)) ^ (12 * L * p) := by rw [← pow_mul]
  calc (bad p L X).card ^ (12 * L * p) * X
      ≤ (bad p L X).card ^ (12 * L * p) * (2 ^ (u + 1)) ^ (12 * L * p) := Nat.mul_le_mul_left _ hX2
    _ = (2 * ((bad p L X).card * 2 ^ u)) ^ (12 * L * p) := by rw [← mul_pow, pow_succ]; ring
    _ ≤ (2 * ((2 * L + p) * X)) ^ (12 * L * p) := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h) _
    _ = (2 * (2 * L + p)) ^ (12 * L * p) * X ^ (12 * L * p) := by rw [← mul_pow]; ring

lemma prime_uniform (p : ℕ) (hp : p.Prime) (L C X : ℕ) (hL : 1 ≤ L) (hpC : p ≤ C) (hX : L ≤ X) :
    (bad p L X).card ^ (12 * L * C) * X ≤ (2 * (2 * L + C)) ^ (12 * L * C) * X ^ (12 * L * C) := by
  have h := prime_power_bound p hp L X hL hX
  have hB : (bad p L X).card ≤ X := (card_filter_le _ _).trans (card_range X).le
  have hE : 12 * L * p ≤ 12 * L * C := Nat.mul_le_mul_left _ hpC
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hE
  have hA : 2 * (2 * L + p) ≤ 2 * (2 * L + C) := by omega
  have hA1 : 1 ≤ 2 * (2 * L + C) := by omega
  calc (bad p L X).card ^ (12 * L * C) * X
      = (bad p L X).card ^ k * ((bad p L X).card ^ (12 * L * p) * X) := by rw [hk, pow_add]; ring
    _ ≤ X ^ k * ((2 * (2 * L + p)) ^ (12 * L * p) * X ^ (12 * L * p)) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hB k) h
    _ ≤ X ^ k * ((2 * (2 * L + C)) ^ (12 * L * C) * X ^ (12 * L * p)) := by
        apply Nat.mul_le_mul_left
        apply Nat.mul_le_mul_right
        calc (2 * (2 * L + p)) ^ (12 * L * p) ≤ (2 * (2 * L + C)) ^ (12 * L * p) := Nat.pow_le_pow_left hA _
          _ ≤ (2 * (2 * L + C)) ^ (12 * L * C) := Nat.pow_le_pow_right hA1 hE
    _ = (2 * (2 * L + C)) ^ (12 * L * C) * X ^ (12 * L * C) := by rw [hk, pow_add]; ring

theorem key (L C : ℕ) (hC : 0 < C) : ∃ d N : ℕ, 1 ≤ d ∧ ∀ X ≥ N,
    ((range X).filter (fun m => ∃ p ∈ C.primeFactors,
      m.centralBinom.factorization p < 2 * ((m + L).descFactorial L).factorization p)).card ^ (d + 1) ≤ X ^ d := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · exact ⟨1, 0, le_rfl, fun X _ => by simp⟩
  · set E := 12 * L * C with hE
    set A0 := 2 * (2 * L + C) with hA0
    set A := (C + 1) * A0 with hA
    have hE1 : 1 ≤ E := by rw [hE]; nlinarith
    have hA1 : 1 ≤ A := by rw [hA, hA0]; nlinarith
    refine ⟨2 * E, max (A ^ (2 * E)) L, by omega, fun X hX => ?_⟩
    have hXA : A ^ (2 * E) ≤ X := le_trans (le_max_left _ _) hX
    have hXL : L ≤ X := le_trans (le_max_right _ _) hX
    have hX1 : 1 ≤ X := le_trans (Nat.one_le_pow _ _ hA1) hXA
    set T := ((range X).filter (fun m => ∃ p ∈ C.primeFactors,
      m.centralBinom.factorization p < 2 * ((m + L).descFactorial L).factorization p)).card with hT
    have hTX : T ≤ X := (card_filter_le _ _).trans (card_range X).le
    -- the union bound, in the form T ^ E * X ≤ A ^ E * X ^ E
    have hmain : T ^ E * X ≤ A ^ E * X ^ E := by
      rcases (C.primeFactors).eq_empty_or_nonempty with he | hne
      · have hT0 : T = 0 := by rw [hT, he]; simp
        rw [hT0, zero_pow (by omega)]; simp
      · obtain ⟨q, hq, hmax⟩ := exists_max_image C.primeFactors (fun p => (bad p L X).card) hne
        have hqp := Nat.prime_of_mem_primeFactors hq
        have hqC : q ≤ C := Nat.le_of_dvd hC (Nat.dvd_of_mem_primeFactors hq)
        have hcard : C.primeFactors.card ≤ C + 1 := by
          calc C.primeFactors.card ≤ (range (C + 1)).card := card_le_card (fun p hp => by
                rw [mem_range]
                have := Nat.le_of_dvd hC (Nat.dvd_of_mem_primeFactors hp)
                omega)
            _ = C + 1 := card_range _
        have hsub : (range X).filter (fun m => ∃ p ∈ C.primeFactors,
            m.centralBinom.factorization p < 2 * ((m + L).descFactorial L).factorization p) ⊆
            C.primeFactors.biUnion (fun p => bad p L X) := by
          intro m hm
          rw [mem_filter] at hm
          obtain ⟨p, hp, hlt⟩ := hm.2
          rw [mem_biUnion]
          exact ⟨p, hp, mem_filter.mpr ⟨hm.1, hlt⟩⟩
        have hTq : T ≤ (C + 1) * (bad q L X).card := by
          calc T ≤ (C.primeFactors.biUnion (fun p => bad p L X)).card := card_le_card hsub
            _ ≤ ∑ p ∈ C.primeFactors, (bad p L X).card := card_biUnion_le
            _ ≤ ∑ _p ∈ C.primeFactors, (bad q L X).card := sum_le_sum hmax
            _ = C.primeFactors.card * (bad q L X).card := by rw [sum_const, smul_eq_mul]
            _ ≤ (C + 1) * (bad q L X).card := Nat.mul_le_mul_right _ hcard
        have hq' := prime_uniform q hqp L C X hL hqC hXL
        calc T ^ E * X ≤ ((C + 1) * (bad q L X).card) ^ E * X := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hTq E)
          _ = (C + 1) ^ E * ((bad q L X).card ^ E * X) := by rw [mul_pow]; ring
          _ ≤ (C + 1) ^ E * (A0 ^ E * X ^ E) := Nat.mul_le_mul_left _ hq'
          _ = A ^ E * X ^ E := by
              show (C + 1) ^ E * (A0 ^ E * X ^ E) = ((C + 1) * A0) ^ E * X ^ E
              rw [mul_pow (C + 1) A0 E, mul_assoc]
    -- from T ^ E * X ≤ A ^ E * X ^ E, T ≤ X and A ^ (2 E) ≤ X
    have hsq : T ^ (2 * E) * X ^ 2 ≤ A ^ (2 * E) * X ^ (2 * E) := by
      calc T ^ (2 * E) * X ^ 2 = (T ^ E * X) ^ 2 := by ring
        _ ≤ (A ^ E * X ^ E) ^ 2 := Nat.pow_le_pow_left hmain 2
        _ = A ^ (2 * E) * X ^ (2 * E) := by ring
    have hX2 : 0 < X ^ 2 := by positivity
    apply Nat.le_of_mul_le_mul_right _ hX2
    calc T ^ (2 * E + 1) * X ^ 2 = T * (T ^ (2 * E) * X ^ 2) := by ring
      _ ≤ X * (A ^ (2 * E) * X ^ (2 * E)) := Nat.mul_le_mul hTX hsq
      _ ≤ X * (X * X ^ (2 * E)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hXA)
      _ = X ^ (2 * E) * X ^ 2 := by ring

end OMA396

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R3_H4_R2.H1 := by
  intro L C hC
  obtain ⟨d, N, hd, h⟩ := OMA396.key L C hC
  exact ⟨d, N, hd, fun X hX => by convert h X hX⟩
