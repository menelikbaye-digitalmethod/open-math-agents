import FormalConjectures.OEIS.«214560»

/-!
Reduction OeisA214560.conjecture.R2.

An odd square ends in 001 in binary. Above those bits, complementing its digits
produces a sum of distinct powers of two, with one summand per additional zero.
-/

-- Credit: @julianibarz
-- The extraction of the odd part follows R1 by @BetAdmin237.

namespace OMA.R_OeisA214560_conjecture_R2

/-- The bound from the Ramanujan–Nagell theorem.
T. Nagell, The Diophantine Equation x² + 7 = 2ⁿ, Ark. Mat. 4 (1961), 185–187. -/
def H1 : Prop :=
  ∀ t k : ℕ, t ^ 2 + 7 = 2 ^ (k + 3) → k ≤ 12

/-- Bound the leading exponent for odd squares with a nonempty bounded set of
missing powers above the three fixed low bits. -/
def H2 : Prop :=
  ∀ r : ℕ, ∃ B : ℕ, ∀ (t k : ℕ) (es : List ℕ),
    es ≠ [] → es.length ≤ r → es.Pairwise (· < ·) →
    (∀ e ∈ es, e + 1 < k) →
    t ^ 2 + 7 + 8 * (es.map (fun e => 2 ^ e)).sum = 2 ^ (k + 3) → k ≤ B

lemma missing_binary_powers (m : ℕ) :
    ∃ es : List ℕ,
      es.length = (Nat.digits 2 m).count 0 ∧ es.Pairwise (· < ·) ∧
      (∀ e ∈ es, e + 1 < (Nat.digits 2 m).length) ∧
      m + (es.map (fun e => 2 ^ e)).sum + 1 = 2 ^ (Nat.digits 2 m).length := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m ≤ 1
    · interval_cases m <;> exact ⟨[], by simp⟩
    have hd := Nat.digits_def' (by norm_num : 1 < (2 : ℕ)) (show 0 < m by omega)
    obtain ⟨es, hlen, horder, hrange, heq⟩ := ih (m / 2) (by omega)
    change m / 2 + (es.map (HPow.hPow (2 : ℕ))).sum + 1 = _ at heq
    have hsorted : (es.map Nat.succ).Pairwise (· < ·) :=
      List.pairwise_map.mpr (horder.imp (fun h => Nat.succ_lt_succ h))
    have hinside : ∀ e ∈ es.map Nat.succ, e + 1 < (Nat.digits 2 m).length := by
      intro e he
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
      rw [hd, List.length_cons]
      exact Nat.succ_lt_succ (hrange f hf)
    have hlength : 0 < (Nat.digits 2 (m / 2)).length := by
      rw [Nat.digits_def' (by norm_num : 1 < (2 : ℕ)) (show 0 < m / 2 by omega)]
      simp
    by_cases hbit : m % 2 = 0
    · refine ⟨0 :: es.map Nat.succ, ?_, ?_, ?_, ?_⟩
      · simpa [hd, hbit] using hlen
      · refine List.pairwise_cons.mpr ⟨?_, hsorted⟩
        intro e he
        obtain ⟨f, _, rfl⟩ := List.mem_map.mp he
        exact Nat.succ_pos f
      · intro e he
        rcases List.mem_cons.mp he with rfl | he
        · simpa [hd] using hlength
        · exact hinside e he
      · simp only [List.map_cons, List.sum_cons, pow_zero, List.map_map, Function.comp_def,
          Nat.succ_eq_add_one, hd, List.length_cons, pow_succ']
        rw [List.sum_map_mul_left]
        omega
    · have hbit : m % 2 = 1 := by omega
      refine ⟨es.map Nat.succ, ?_, hsorted, hinside, ?_⟩
      · simpa [hd, hbit] using hlen
      · simp only [List.map_map, Function.comp_def, Nat.succ_eq_add_one,
          hd, List.length_cons, pow_succ']
        rw [List.sum_map_mul_left]
        omega

lemma odd_square_tail {t : ℕ} (ht : Odd t) (ht1 : 1 < t) :
    ∃ q : ℕ, t ^ 2 = 8 * q + 1 ∧ OeisA214560.a t = (Nat.digits 2 q).count 0 + 2 := by
  obtain ⟨u, hu⟩ := ht
  have hparity : 2 ∣ u * (u + 1) := by
    rcases Nat.even_or_odd u with h | h
    · exact dvd_mul_of_dvd_left h.two_dvd _
    · exact dvd_mul_of_dvd_right h.add_one.two_dvd _
  obtain ⟨q, hq⟩ := hparity
  have hsq : t ^ 2 = 8 * q + 1 := by
    calc
      t ^ 2 = 4 * (u * (u + 1)) + 1 := by rw [hu]; ring
      _ = 8 * q + 1 := by rw [hq]; ring
  have hqpos : q ≠ 0 := by
    have ht2 : 2 ^ 2 ≤ t ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have htwo : 1 < (2 : ℕ) := by norm_num
  have hd0 : Nat.digits 2 (2 * q) = 0 :: Nat.digits 2 q :=
    Nat.digits_base_mul htwo (Nat.pos_of_ne_zero hqpos)
  have hd00 : Nat.digits 2 (2 * (2 * q)) = 0 :: Nat.digits 2 (2 * q) :=
    Nat.digits_base_mul htwo (by positivity)
  have hd1 : Nat.digits 2 (1 + 2 * (2 * (2 * q))) = 1 :: Nat.digits 2 (2 * (2 * q)) :=
    Nat.digits_add 2 htwo 1 _ (by norm_num) (Or.inl one_ne_zero)
  have hdigits : Nat.digits 2 (t ^ 2) = 1 :: 0 :: 0 :: Nat.digits 2 q := by
    rw [hsq, show 8 * q + 1 = 1 + 2 * (2 * (2 * q)) by omega, hd1, hd00, hd0]
  exact ⟨q, hsq, by simp [OeisA214560.a, show t ≠ 0 by omega, hdigits]⟩

lemma zeros_mul_two_pow (v t : ℕ) (ht : 0 < t) :
    OeisA214560.a (2 ^ v * t) = OeisA214560.a t + 2 * v := by
  have hp : 2 ^ v * t ≠ 0 := by positivity
  have hs : (2 ^ v * t) ^ 2 = 2 ^ (2 * v) * t ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm v 2]
  unfold OeisA214560.a
  rw [if_neg hp, if_neg ht.ne', hs, Nat.digits_base_pow_mul (by norm_num) (by positivity)]
  simp [Nat.add_comm]

theorem main : H1 → H2 → type_of% @OeisA214560.conjecture := by
  intro h1 h2 x
  obtain ⟨B, hB⟩ := h2 x
  let M := 2 ^ (max 12 B + 3)
  refine ⟨2 ^ x * M, ?_⟩
  intro n hn
  have hn0 : n ≠ 0 := by omega
  obtain ⟨v, t, ht, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn0
  rw [zeros_mul_two_pow v t ht.pos]
  by_contra! hz
  have hv : v ≤ x := by omega
  have htM : M < t := by
    by_contra! htM
    have hbound : 2 ^ v * t ≤ 2 ^ x * M :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hv) htM
    omega
  have hMpos : 0 < M := by dsimp [M]; positivity
  obtain ⟨q, hsq, hd⟩ := odd_square_tail ht (by omega)
  obtain ⟨es, hlen, horder, hrange, heq⟩ := missing_binary_powers q
  let k := (Nat.digits 2 q).length
  have hlenx : es.length ≤ x := by omega
  have heq' : t ^ 2 + 7 + 8 * (es.map (fun e => 2 ^ e)).sum = 2 ^ (k + 3) := by
    change q + (es.map (fun e => 2 ^ e)).sum + 1 = 2 ^ k at heq
    rw [pow_add, show (2 : ℕ) ^ 3 = 8 by norm_num]
    omega
  have hk : k ≤ max 12 B := by
    by_cases hnil : es = []
    · have hbase : t ^ 2 + 7 = 2 ^ (k + 3) := by simpa [hnil] using heq'
      exact (h1 t k hbase).trans (le_max_left _ _)
    · exact (hB t k es hnil hlenx horder hrange heq').trans (le_max_right _ _)
  have hpow : 2 ^ (k + 3) ≤ M := Nat.pow_le_pow_right (by norm_num) (by omega)
  have htsq : t ≤ t ^ 2 := by
    nth_rw 1 [← pow_one t]
    exact Nat.pow_le_pow_right ht.pos (by norm_num)
  omega

end OMA.R_OeisA214560_conjecture_R2
