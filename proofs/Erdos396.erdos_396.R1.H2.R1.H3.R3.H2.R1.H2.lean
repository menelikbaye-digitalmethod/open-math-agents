import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H2_R1
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R1.H3.R3.H2.R1.H2: hypothesis H2 of reduction
-- Erdos396.erdos_396.R1.H2.R1.H3.R3.H2.R1 (credit for the reduction: @threepeakschallenge).
-- H2: for L >= 2 and d > 0, eventually fewer than N / (d (L + 1)) of the a < N have
-- v2(centralBinom (a + L)) < v2((a + L).descFactorial L).
-- Proof: with s the binary digit sum, Legendre's formula gives v2(centralBinom m) = s(m) and
-- v2(m.descFactorial L) = L + s(m - L) - s(m), so a bad a satisfies 2 s(a + L) < L + s(a). Split
-- a = q 2^K + r: if r + L < 2^K then s(q) < L + K, so the next B binary digits of a above position
-- K hold fewer than T = L + K ones; otherwise r lies in the last L residues mod 2^K. Counting by
-- residues, the first kind has at most (N / 2^(K+B) + 1) 2^K A members, where A counts the B-bit
-- numbers with fewer than T ones, and A 2^(B-T) <= 3^B because the sum of 2^(B - s(r)) over
-- B-bit r is 3^B; the second kind has at most (N / 2^K + 1) L members. Choosing 2^K >= 4 d (L+1) L
-- and B = 3 * 2^T * 4 d (L+1) (so 3^B * B <= 3 * 4^B) makes each part at most N / (4 d (L+1)).

namespace OMAStepE396DyadicDensity

open Finset

/-- binary digit sum recursion -/
theorem s_rec (n : ℕ) : (Nat.digits 2 n).sum = n % 2 + (Nat.digits 2 (n / 2)).sum := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [Nat.digits_def' (by norm_num) hn, List.sum_cons]

theorem s_append (K : ℕ) : ∀ q r : ℕ, r < 2 ^ K →
    (Nat.digits 2 (q * 2 ^ K + r)).sum = (Nat.digits 2 q).sum + (Nat.digits 2 r).sum := by
  induction K with
  | zero =>
    intro q r hr
    have : r = 0 := by simpa using hr
    subst this
    simp
  | succ K ih =>
    intro q r hr
    have hP : 0 < 2 ^ K := pow_pos (by norm_num) K
    have hr2 : r / 2 < 2 ^ K := by
      rw [pow_succ] at hr
      omega
    rw [s_rec (q * 2 ^ (K + 1) + r), s_rec r]
    have e : q * 2 ^ (K + 1) + r = 2 * (q * 2 ^ K) + r := by ring
    have h1 : (q * 2 ^ (K + 1) + r) % 2 = r % 2 := by
      rw [e]
      omega
    have h2 : (q * 2 ^ (K + 1) + r) / 2 = q * 2 ^ K + r / 2 := by
      rw [e]
      omega
    rw [h1, h2, ih q (r / 2) hr2]
    ring

theorem s_le (K : ℕ) : ∀ r : ℕ, r < 2 ^ K → (Nat.digits 2 r).sum ≤ K := by
  induction K with
  | zero =>
    intro r hr
    have : r = 0 := by simpa using hr
    subst this
    simp
  | succ K ih =>
    intro r hr
    have hr2 : r / 2 < 2 ^ K := by
      rw [pow_succ] at hr
      omega
    rw [s_rec r]
    have := ih (r / 2) hr2
    omega

theorem s_mod_le (q B : ℕ) : (Nat.digits 2 (q % 2 ^ B)).sum ≤ (Nat.digits 2 q).sum := by
  have h := s_append B (q / 2 ^ B) (q % 2 ^ B) (Nat.mod_lt _ (pow_pos (by norm_num) B))
  rw [Nat.div_add_mod'] at h
  omega

theorem s_two_mul (m : ℕ) : (Nat.digits 2 (2 * m)).sum = (Nat.digits 2 m).sum := by
  have h := s_append 1 m 0 (by norm_num)
  simp only [pow_one, add_zero, Nat.digits_zero, List.sum_nil] at h
  rw [mul_comm]
  exact h

theorem legendre_two (n : ℕ) : padicValNat 2 n.factorial + (Nat.digits 2 n).sum = n := by
  have h := sub_one_mul_padicValNat_factorial (p := 2) n
  have hle := Nat.digit_sum_le 2 n
  simp only [Nat.add_one_sub_one, one_mul] at h
  omega

theorem v2_centralBinom (m : ℕ) : m.centralBinom.factorization 2 = (Nat.digits 2 m).sum := by
  rw [Nat.factorization_def _ Nat.prime_two]
  have hfac : m.centralBinom * m.factorial * m.factorial = (2 * m).factorial := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    have := Nat.choose_mul_factorial_mul_factorial (n := 2 * m) (k := m) (by omega)
    rwa [show 2 * m - m = m by omega] at this
  have hC : m.centralBinom ≠ 0 := (Nat.centralBinom_pos m).ne'
  have hF : m.factorial ≠ 0 := Nat.factorial_ne_zero m
  have hv := congrArg (padicValNat 2) hfac
  rw [padicValNat.mul (mul_ne_zero hC hF) hF, padicValNat.mul hC hF] at hv
  have l1 := legendre_two m
  have l2 := legendre_two (2 * m)
  rw [s_two_mul] at l2
  omega

theorem v2_descFactorial (m L : ℕ) (hL : L ≤ m) :
    (m.descFactorial L).factorization 2 + (Nat.digits 2 m).sum = L + (Nat.digits 2 (m - L)).sum := by
  rw [Nat.factorization_def _ Nat.prime_two]
  have hfac := Nat.factorial_mul_descFactorial hL
  have hD : m.descFactorial L ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hfac
    exact Nat.factorial_ne_zero m hfac.symm
  have hv := congrArg (padicValNat 2) hfac
  rw [padicValNat.mul (Nat.factorial_ne_zero _) hD] at hv
  have l1 := legendre_two m
  have l2 := legendre_two (m - L)
  omega

/-- A bad `a` has small digit sum of `a + L` compared to `a`. -/
theorem bad_digits (a L : ℕ)
    (h : (a + L).centralBinom.factorization 2 < ((a + L).descFactorial L).factorization 2) :
    2 * (Nat.digits 2 (a + L)).sum < L + (Nat.digits 2 a).sum := by
  rw [v2_centralBinom] at h
  have hd := v2_descFactorial (a + L) L (by omega)
  rw [show a + L - L = a by omega] at hd
  omega

/-- A bad `a` either is within `L` of the next multiple of `2^K`, or `a / 2^K` has few binary ones. -/
theorem bad_split (a L K : ℕ) (h : 2 * (Nat.digits 2 (a + L)).sum < L + (Nat.digits 2 a).sum) :
    2 ^ K - L ≤ a % 2 ^ K ∨ (Nat.digits 2 (a / 2 ^ K)).sum < L + K := by
  by_cases hc : a % 2 ^ K + L < 2 ^ K
  · right
    have hP : 0 < 2 ^ K := pow_pos (by norm_num) K
    have ha : a = a / 2 ^ K * 2 ^ K + a % 2 ^ K := (Nat.div_add_mod' a (2 ^ K)).symm
    have h1 := s_append K (a / 2 ^ K) (a % 2 ^ K) (Nat.mod_lt _ hP)
    have h2 := s_append K (a / 2 ^ K) (a % 2 ^ K + L) hc
    have h3 := s_le K (a % 2 ^ K) (Nat.mod_lt _ hP)
    rw [← ha] at h1
    rw [show a / 2 ^ K * 2 ^ K + (a % 2 ^ K + L) = a + L by omega] at h2
    omega
  · left
    omega

/-- Counting by residues modulo `Q`. -/
theorem card_filter_mod_le (N Q : ℕ) (hQ : 0 < Q) (P : ℕ → Prop) [DecidablePred P] :
    ((range N).filter (fun a => P (a % Q))).card ≤ (N / Q + 1) * ((range Q).filter P).card := by
  rw [← card_range (N / Q + 1), ← card_product]
  apply card_le_card_of_injOn (fun a => (a / Q, a % Q))
  · intro a ha
    simp only [coe_filter, Set.mem_setOf_eq, mem_range] at ha
    simp only [coe_product, coe_range, coe_filter, Set.mem_prod, Set.mem_Iio, Set.mem_setOf_eq, mem_range]
    refine ⟨?_, Nat.mod_lt _ hQ, ha.2⟩
    have := Nat.div_le_div_right (c := Q) ha.1.le
    omega
  · intro a _ b _ hab
    simp only [Prod.mk.injEq] at hab
    rw [← Nat.div_add_mod a Q, ← Nat.div_add_mod b Q, hab.1, hab.2]

/-- The residues `c < 2^(K+B)` whose block `c / 2^K` has fewer than `T` ones. -/
theorem card_block_le (K B T : ℕ) :
    ((range (2 ^ (K + B))).filter (fun c => (Nat.digits 2 (c / 2 ^ K % 2 ^ B)).sum < T)).card ≤
      2 ^ K * ((range (2 ^ B)).filter (fun r => (Nat.digits 2 r).sum < T)).card := by
  have key : ((range (2 ^ (K + B))).filter (fun c => (Nat.digits 2 (c / 2 ^ K % 2 ^ B)).sum < T)).card ≤
      ((range (2 ^ K)) ×ˢ ((range (2 ^ B)).filter (fun r => (Nat.digits 2 r).sum < T))).card := by
    apply card_le_card_of_injOn (fun c => (c % 2 ^ K, c / 2 ^ K % 2 ^ B))
    · intro c hc
      simp only [coe_filter, Set.mem_setOf_eq, mem_range] at hc
      simp only [coe_product, coe_range, coe_filter, Set.mem_prod, Set.mem_Iio, Set.mem_setOf_eq, mem_range]
      exact ⟨Nat.mod_lt _ (pow_pos (by norm_num) K), Nat.mod_lt _ (pow_pos (by norm_num) B), hc.2⟩
    · intro a ha b hb hab
      simp only [coe_filter, Set.mem_setOf_eq, mem_range] at ha hb
      simp only [Prod.mk.injEq] at hab
      have hPa : a / 2 ^ K < 2 ^ B := by
        rw [Nat.div_lt_iff_lt_mul (pow_pos (by norm_num) K), ← pow_add, add_comm]
        exact ha.1
      have hPb : b / 2 ^ K < 2 ^ B := by
        rw [Nat.div_lt_iff_lt_mul (pow_pos (by norm_num) K), ← pow_add, add_comm]
        exact hb.1
      rw [Nat.mod_eq_of_lt hPa, Nat.mod_eq_of_lt hPb] at hab
      rw [← Nat.div_add_mod a (2 ^ K), ← Nat.div_add_mod b (2 ^ K), hab.1, hab.2]
  rwa [card_product, card_range] at key

/-- Weighted count of all `B`-bit numbers: the sum of `2^(B - s(r))` is `3^B`. -/
theorem sum_weights (B : ℕ) :
    ∑ r ∈ range (2 ^ B), 2 ^ (B - (Nat.digits 2 r).sum) = 3 ^ B := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [pow_succ, mul_two, sum_range_add]
    have h1 : ∀ r ∈ range (2 ^ B), 2 ^ (B + 1 - (Nat.digits 2 r).sum) = 2 * 2 ^ (B - (Nat.digits 2 r).sum) := by
      intro r hr
      have := s_le B r (mem_range.mp hr)
      rw [show B + 1 - (Nat.digits 2 r).sum = (B - (Nat.digits 2 r).sum) + 1 by omega, pow_succ]
      ring
    have h2 : ∀ r ∈ range (2 ^ B), 2 ^ (B + 1 - (Nat.digits 2 (2 ^ B + r)).sum) =
        2 ^ (B - (Nat.digits 2 r).sum) := by
      intro r hr
      have hs := s_append B 1 r (mem_range.mp hr)
      rw [one_mul] at hs
      rw [hs, show (Nat.digits 2 1).sum = 1 by norm_num,
        show B + 1 - (1 + (Nat.digits 2 r).sum) = B - (Nat.digits 2 r).sum by omega]
    rw [sum_congr rfl h1, sum_congr rfl h2, ← mul_sum, ih]
    ring

/-- Numbers with few ones are rare: `A * 2^(B - T) ≤ 3^B`. -/
theorem few_ones (B T : ℕ) :
    ((range (2 ^ B)).filter (fun r => (Nat.digits 2 r).sum < T)).card * 2 ^ (B - T) ≤ 3 ^ B := by
  rw [← sum_weights B, card_eq_sum_ones, sum_mul]
  calc ∑ r ∈ (range (2 ^ B)).filter (fun r => (Nat.digits 2 r).sum < T), 1 * 2 ^ (B - T)
      ≤ ∑ r ∈ (range (2 ^ B)).filter (fun r => (Nat.digits 2 r).sum < T),
          2 ^ (B - (Nat.digits 2 r).sum) := by
        apply sum_le_sum
        intro r hr
        rw [mem_filter] at hr
        rw [one_mul]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
    _ ≤ ∑ r ∈ range (2 ^ B), 2 ^ (B - (Nat.digits 2 r).sum) :=
        sum_le_sum_of_subset (filter_subset _ _)

theorem bernoulli_three (B : ℕ) : 3 ^ B * (3 + B) ≤ 3 * 4 ^ B := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [pow_succ, pow_succ]
    have h3 : 3 ^ B ≤ 4 ^ B := Nat.pow_le_pow_left (by norm_num) B
    nlinarith

theorem card_tail_le (K L : ℕ) : ((range (2 ^ K)).filter (fun c => 2 ^ K - L ≤ c)).card ≤ L := by
  have hsub : (range (2 ^ K)).filter (fun c => 2 ^ K - L ≤ c) ⊆ Ico (2 ^ K - L) (2 ^ K) := by
    intro c hc
    rw [mem_filter, mem_range] at hc
    rw [mem_Ico]
    exact ⟨hc.2, hc.1⟩
  have := card_le_card hsub
  rw [Nat.card_Ico] at this
  omega

theorem dyadic_density (L d : ℕ) (hd : 0 < d) (hL : 2 ≤ L) :
    ∃ M : ℕ, ∀ N ≥ M,
      d * (L + 1) * ((Finset.range N).filter (fun a =>
        (a + L).centralBinom.factorization 2 < ((a + L).descFactorial L).factorization 2)).card < N := by
  classical
  obtain ⟨c, hc⟩ : ∃ c, c = d * (L + 1) := ⟨_, rfl⟩
  rw [← hc]
  have hc1 : 1 ≤ c := by rw [hc]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  obtain ⟨K, hK⟩ : ∃ K, K = 4 * c * L := ⟨_, rfl⟩
  have hKpow : 4 * c * L ≤ 2 ^ K := by rw [← hK]; exact (Nat.lt_two_pow_self).le
  obtain ⟨T, hT⟩ : ∃ T, T = L + K := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = 2 ^ T * (4 * c) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = 3 * X := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = ((range (2 ^ B)).filter (fun r => (Nat.digits 2 r).sum < T)).card :=
    ⟨_, rfl⟩
  have hTX : T ≤ X := by
    have h1 : T < 2 ^ T := Nat.lt_two_pow_self
    have h2 : 2 ^ T ≤ 2 ^ T * (4 * c) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hBT : T ≤ B := by omega
  have hA4 : 4 * c * A ≤ 2 ^ B := by
    have h1 := few_ones B T
    rw [← hA] at h1
    have h2 := bernoulli_three B
    have h3 : 3 ^ B * X ≤ 4 ^ B := by
      have : 3 ^ B * (3 * X) ≤ 3 * 4 ^ B := by
        calc 3 ^ B * (3 * X) ≤ 3 ^ B * (3 + B) := by
              apply Nat.mul_le_mul_left
              omega
          _ ≤ 3 * 4 ^ B := h2
      nlinarith
    have h4 : 2 ^ (B - T) * 2 ^ T = 2 ^ B := by
      rw [← pow_add, Nat.sub_add_cancel hBT]
    have h5 : 4 ^ B = 2 ^ B * 2 ^ B := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, mul_pow]
    have h6 : A * 2 ^ B * (4 * c) ≤ 2 ^ B * 2 ^ B := by
      calc A * 2 ^ B * (4 * c) = A * 2 ^ (B - T) * (2 ^ T * (4 * c)) := by rw [← h4]; ring
        _ ≤ 3 ^ B * (2 ^ T * (4 * c)) := Nat.mul_le_mul_right _ h1
        _ = 3 ^ B * X := by rw [hX]
        _ ≤ 4 ^ B := h3
        _ = 2 ^ B * 2 ^ B := h5
    have hpos : 0 < 2 ^ B := pow_pos (by norm_num) B
    have h7 : 2 ^ B * (A * (4 * c)) ≤ 2 ^ B * 2 ^ B := by
      calc 2 ^ B * (A * (4 * c)) = A * 2 ^ B * (4 * c) := by ring
        _ ≤ 2 ^ B * 2 ^ B := h6
    have h8 := Nat.le_of_mul_le_mul_left h7 hpos
    calc 4 * c * A = A * (4 * c) := by ring
      _ ≤ 2 ^ B := h8
  refine ⟨4 * c * (L + 2 ^ K * A) + 1, fun N hN => ?_⟩
  have hK0 : 0 < 2 ^ K := pow_pos (by norm_num) K
  have hKB0 : 0 < 2 ^ (K + B) := pow_pos (by norm_num) (K + B)
  have hsub : (range N).filter (fun a =>
        (a + L).centralBinom.factorization 2 < ((a + L).descFactorial L).factorization 2) ⊆
      (range N).filter (fun a => 2 ^ K - L ≤ a % 2 ^ K) ∪
        (range N).filter (fun a => (Nat.digits 2 (a / 2 ^ K % 2 ^ B)).sum < T) := by
    intro a ha
    rw [mem_filter] at ha
    rw [mem_union, mem_filter, mem_filter]
    rcases bad_split a L K (bad_digits a L ha.2) with h | h
    · left
      exact ⟨ha.1, h⟩
    · right
      refine ⟨ha.1, lt_of_le_of_lt (s_mod_le _ B) ?_⟩
      rw [hT]
      exact h
  have hcarry : ((range N).filter (fun a => 2 ^ K - L ≤ a % 2 ^ K)).card ≤ (N / 2 ^ K + 1) * L := by
    calc ((range N).filter (fun a => 2 ^ K - L ≤ a % 2 ^ K)).card
        ≤ (N / 2 ^ K + 1) * ((range (2 ^ K)).filter (fun c => 2 ^ K - L ≤ c)).card :=
          card_filter_mod_le N (2 ^ K) hK0 (fun c => 2 ^ K - L ≤ c)
      _ ≤ (N / 2 ^ K + 1) * L := Nat.mul_le_mul_left _ (card_tail_le K L)
  have hfew : ((range N).filter (fun a => (Nat.digits 2 (a / 2 ^ K % 2 ^ B)).sum < T)).card ≤
      (N / 2 ^ (K + B) + 1) * (2 ^ K * A) := by
    have heq : (range N).filter (fun a => (Nat.digits 2 (a / 2 ^ K % 2 ^ B)).sum < T) =
        (range N).filter (fun a => (Nat.digits 2 (a % 2 ^ (K + B) / 2 ^ K % 2 ^ B)).sum < T) := by
      apply filter_congr
      intro a _
      rw [pow_add, Nat.mod_mul_right_div_self, Nat.mod_mod]
    rw [heq]
    calc ((range N).filter (fun a => (Nat.digits 2 (a % 2 ^ (K + B) / 2 ^ K % 2 ^ B)).sum < T)).card
        ≤ (N / 2 ^ (K + B) + 1) *
            ((range (2 ^ (K + B))).filter (fun c => (Nat.digits 2 (c / 2 ^ K % 2 ^ B)).sum < T)).card :=
          card_filter_mod_le N (2 ^ (K + B)) hKB0 (fun c => (Nat.digits 2 (c / 2 ^ K % 2 ^ B)).sum < T)
      _ ≤ (N / 2 ^ (K + B) + 1) * (2 ^ K * A) := by
          apply Nat.mul_le_mul_left
          rw [hA]
          exact card_block_le K B T
  have hbad := (card_le_card hsub).trans (card_union_le _ _)
  obtain ⟨x, hx⟩ : ∃ x, x = N / 2 ^ K := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = N / 2 ^ (K + B) := ⟨_, rfl⟩
  rw [← hx] at hcarry
  rw [← hy] at hfew
  have hxN : x * 2 ^ K ≤ N := by rw [hx]; exact Nat.div_mul_le_self N _
  have hyN : y * 2 ^ (K + B) ≤ N := by rw [hy]; exact Nat.div_mul_le_self N _
  have h1 : 4 * (c * (x * L)) ≤ N := by
    calc 4 * (c * (x * L)) = x * (4 * c * L) := by ring
      _ ≤ x * 2 ^ K := Nat.mul_le_mul_left _ hKpow
      _ ≤ N := hxN
  have h2 : 4 * (c * (y * (2 ^ K * A))) ≤ N := by
    calc 4 * (c * (y * (2 ^ K * A))) = y * 2 ^ K * (4 * c * A) := by ring
      _ ≤ y * 2 ^ K * 2 ^ B := Nat.mul_le_mul_left _ hA4
      _ = y * 2 ^ (K + B) := by rw [pow_add]; ring
      _ ≤ N := hyN
  have h3 : 4 * (c * (L + 2 ^ K * A)) < N := by
    have : 4 * c * (L + 2 ^ K * A) = 4 * (c * (L + 2 ^ K * A)) := by ring
    omega
  set bad := ((range N).filter (fun a =>
        (a + L).centralBinom.factorization 2 < ((a + L).descFactorial L).factorization 2)).card
  have hsplit : c * bad ≤ c * (x * L) + c * (y * (2 ^ K * A)) + c * (L + 2 ^ K * A) := by
    calc c * bad ≤ c * ((x + 1) * L + (y + 1) * (2 ^ K * A)) :=
          Nat.mul_le_mul_left _ (hbad.trans (Nat.add_le_add hcarry hfew))
      _ = c * (x * L) + c * (y * (2 ^ K * A)) + c * (L + 2 ^ K * A) := by ring
  omega

end OMAStepE396DyadicDensity

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H2_R1.H2 :=
  fun L d hd hL => OMAStepE396DyadicDensity.dyadic_density L d hd hL
