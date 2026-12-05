import OMAReductions.R_Erdos396_erdos_396_R2_H2_R5_H2_R1_H1_R1

/-! Count carry-free cofactors in two bands with endpoints 2^s, 3^s and 4^s. -/

open Finset
open scoped Classical

namespace OMA
namespace MiddleProduct

/-- If each truncated doubling is carry-free, each digit is in the lower half. -/
private theorem digit_small (p q j : ℕ) (hp : 0 < p)
    (h : ∀ i : ℕ, 2 * (q % p ^ i) < p ^ i) :
    q / p ^ j % p < (p + 1) / 2 := by
  have hj := h (j + 1)
  rw [pow_succ] at hj
  have hpj : 0 < p ^ j := pow_pos hp _
  have hb : (q % (p ^ j * p)) / p ^ j * p ^ j ≤ q % (p ^ j * p) :=
    Nat.div_mul_le_self _ _
  rw [Nat.mod_mul_right_div_self] at hb
  have hc : 2 * (q / p ^ j % p) < p := by
    by_contra! hn
    have hm := Nat.mul_le_mul_right (p ^ j) hn
    rw [mul_assoc, mul_comm p] at hm
    omega
  omega

/-- Count allowed low digits by peeling one digit and retaining the quotient. -/
private theorem word_count (p K : ℕ) (hp : 0 < p) (r : ℕ) :
    ((range (K * p ^ r)).filter
      (fun q => ∀ j < r, q / p ^ j % p < (p + 1) / 2)).card
      ≤ K * ((p + 1) / 2) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    let qs := (range (K * p ^ r)).filter
      (fun q => ∀ j < r, q / p ^ j % p < (p + 1) / 2)
    let digits := range ((p + 1) / 2)
    have hc : ((range (K * p ^ (r + 1))).filter
        (fun q => ∀ j < r + 1, q / p ^ j % p < (p + 1) / 2)).card ≤
        (qs ×ˢ digits).card := by
      apply card_le_card_of_injOn (fun q : ℕ => (q / p, q % p))
      · intro q hq
        obtain ⟨hq, hsmall⟩ := mem_filter.mp hq
        refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩, mem_range.mpr ?_⟩
        · apply (Nat.div_lt_iff_lt_mul hp).mpr
          simpa only [pow_succ, mul_assoc] using mem_range.mp hq
        · intro j hj
          rw [Nat.div_div_eq_div_mul, ← pow_succ']
          exact hsmall (j + 1) (by omega)
        · simpa using hsmall 0 (by omega)
      · intro q _ q' _ heq
        exact Nat.ext_div_mod (congrArg Prod.fst heq) (congrArg Prod.snd heq)
    rw [card_product, card_range] at hc
    simpa only [pow_succ, mul_assoc] using hc.trans (Nat.mul_le_mul_right _ ih)

/-- A prime in this range has at most five ninths of its digits available. -/
private theorem one_prime (X p r : ℕ) (hp : 9 ≤ p) (hperiod : p ^ (r + 1) ≤ X) :
    let S := (range X).filter (fun x => ∃ q : ℕ, x = p * q ∧
      ∀ j : ℕ, 2 * (q % p ^ j) < p ^ j)
    (9 : ℕ) ^ r * S.card * p ≤ 2 * X * 5 ^ r := by
  dsimp only
  let S := (range X).filter (fun x => ∃ q : ℕ, x = p * q ∧
      ∀ j : ℕ, 2 * (q % p ^ j) < p ^ j)
  let K := X / p ^ (r + 1) + 1
  let W := (range (K * p ^ r)).filter
      (fun q => ∀ j < r, q / p ^ j % p < (p + 1) / 2)
  have hp0 : 0 < p := by omega
  have hcover : X < K * p ^ (r + 1) := by
    dsimp [K]
    rw [add_mul, one_mul]
    have hdiv := Nat.mod_add_div X (p ^ (r + 1))
    have hmod := Nat.mod_lt X (pow_pos hp0 (r + 1))
    rw [mul_comm (X / p ^ (r + 1))]
    omega
  have hCard : S.card ≤ W.card := by
    apply card_le_card_of_injOn (fun x : ℕ => x / p)
    · intro x hx
      obtain ⟨hx, q, rfl, hdigit⟩ := mem_filter.mp hx
      change p * q / p ∈ W
      rw [Nat.mul_div_cancel_left _ hp0]
      refine mem_filter.mpr ⟨mem_range.mpr ?_, fun j _ => digit_small p q j hp0 hdigit⟩
      apply (Nat.mul_lt_mul_left hp0).mp
      calc
        p * q < X := mem_range.mp hx
        _ < K * p ^ (r + 1) := hcover
        _ = p * (K * p ^ r) := by rw [pow_succ]; ring
    · intro x hx y hy hxy
      obtain ⟨_, q, rfl, _⟩ := mem_filter.mp hx
      obtain ⟨_, q', rfl, _⟩ := mem_filter.mp hy
      simp only [Nat.mul_div_cancel_left _ hp0] at hxy
      rw [hxy]
  have hW := hCard.trans (word_count p K hp0 r)
  have hRate : 9 ^ r * ((p + 1) / 2) ^ r ≤ 5 ^ r * p ^ r := by
    rw [← mul_pow, ← mul_pow]
    apply Nat.pow_le_pow_left
    omega
  have hBlocks : K * p ^ (r + 1) ≤ 2 * X := by
    dsimp [K]
    rw [add_mul, one_mul]
    have := Nat.div_mul_le_self X (p ^ (r + 1))
    omega
  change 9 ^ r * S.card * p ≤ _
  calc
    _ ≤ 9 ^ r * (K * ((p + 1) / 2) ^ r) * p := by gcongr
    _ = K * (9 ^ r * ((p + 1) / 2) ^ r) * p := by ring
    _ ≤ K * (5 ^ r * p ^ r) * p := by gcongr
    _ = (K * p ^ (r + 1)) * 5 ^ r := by rw [pow_succ]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ hBlocks


/-- Bound an entire band of candidate divisors by its endpoints. -/
private theorem band_count (X r A B : ℕ) (hA : 8 ≤ A) (hB : B ^ (r + 1) ≤ X) :
    let F := (range X).filter (fun x => ∃ p ∈ Ioc A B, ∃ q : ℕ,
      x = p * q ∧ ∀ j : ℕ, 2 * (q % p ^ j) < p ^ j)
    (F.card : ℝ) ≤ 2 * (X : ℝ) * ((5 / 9 : ℝ) ^ r) * (B : ℝ) / A := by
  dsimp only
  let P := Ioc A B
  let S (p : ℕ) := (range X).filter (fun x => ∃ q : ℕ,
    x = p * q ∧ ∀ j : ℕ, 2 * (q % p ^ j) < p ^ j)
  let F := (range X).filter (fun x => ∃ p ∈ P, ∃ q : ℕ,
    x = p * q ∧ ∀ j : ℕ, 2 * (q % p ^ j) < p ^ j)
  have hF : F ⊆ P.biUnion S := by
    intro x hx
    obtain ⟨hx, p, hp, hq⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨hx, hq⟩⟩
  have hcard : P.card ≤ B := by
    have hsub : P ⊆ Icc 1 B := by
      intro p hp
      obtain ⟨hl, hu⟩ := mem_Ioc.mp hp
      exact mem_Icc.mpr ⟨by omega, hu⟩
    simpa using card_le_card hsub
  have hA0 : (0 : ℝ) < A := by exact_mod_cast (show 0 < A by omega)
  let c : ℝ := 2 * (X : ℝ) * (5 / 9 : ℝ) ^ r
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  have hpCard (p : ℕ) (hp : p ∈ P) : ((S p).card : ℝ) ≤ c / A := by
    obtain ⟨hl, hu⟩ := mem_Ioc.mp hp
    have hraw : (9 : ℕ) ^ r * (S p).card * p ≤ 2 * X * 5 ^ r :=
      one_prime X p r (by omega) ((Nat.pow_le_pow_left hu _).trans hB)
    have hreal : (9 : ℝ) ^ r * ((S p).card : ℝ) * (p : ℝ) ≤ 2 * (X : ℝ) * (5 : ℝ) ^ r := by
      exact_mod_cast hraw
    have hpA : (A : ℝ) ≤ p := by exact_mod_cast hl.le
    have h := (mul_le_mul_of_nonneg_left hpA
      (show 0 ≤ (9 : ℝ) ^ r * ((S p).card : ℝ) by positivity)).trans hreal
    apply (le_div_iff₀ hA0).mpr
    apply (mul_le_mul_iff_of_pos_left (show 0 < (9 : ℝ) ^ r by positivity)).mp
    calc
      _ = (9 : ℝ)^r * ((S p).card : ℝ) * A := by ring
      _ ≤ _ := h.trans_eq (by dsimp [c]; rw [div_pow]; field_simp)
  have hsum : F.card ≤ ∑ p ∈ P, (S p).card :=
    (card_le_card hF).trans (card_biUnion_le)
  have hsumR : (F.card : ℝ) ≤ ∑ p ∈ P, ((S p).card : ℝ) := by exact_mod_cast hsum
  change (F.card : ℝ) ≤ _
  calc
    _ ≤ ∑ p ∈ P, ((S p).card : ℝ) := hsumR
    _ ≤ ∑ _p ∈ P, c / A := sum_le_sum hpCard
    _ = (P.card : ℝ) * (c / A) := by simp
    _ ≤ (B : ℝ) * (c / A) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = _ := by dsimp [c]; ring

end MiddleProduct
end OMA

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R5_H2_R1_H1_R1.H1 := by
  classical
  intro k M
  by_cases hM : M = 0
  · subst M
    exact ⟨0, fun _ _ _ _ => by simp⟩
  have hlim : Filter.Tendsto (fun s : ℕ => (36 / 5 : ℝ) * M * (25 / 27 : ℝ) ^ s)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (25 / 27 : ℝ)) (by norm_num : (25 / 27 : ℝ) < 1)).const_mul
        ((36 / 5 : ℝ) * M)
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.mp (hlim.eventually_lt_const (by norm_num : (0 : ℝ) < 1))
  refine ⟨max a 4, fun s T hs hT => ?_⟩
  let Q := 2 ^ s
  let L := 3 ^ s
  let X := M * T
  let r := 2 * s - 1
  have hs4 : 4 ≤ s := le_trans (le_max_right _ _) hs
  have hQ : 8 ≤ Q := by
    have h := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hs4
    simpa [Q] using (show 8 ≤ 2 ^ s from le_trans (by decide : 8 ≤ 2 ^ 4) h)
  have hLQ : Q ≤ L := Nat.pow_le_pow_left (by decide) _
  have htop : Q ^ 2 = 4 ^ s := by
    dsimp [Q]
    rw [pow_two, ← mul_pow]
    norm_num
  have hL : L ≤ Q ^ 2 := htop ▸ (Nat.pow_le_pow_left (by decide) s : 3 ^ s ≤ 4 ^ s)
  have hXT : T ≤ X := by
    dsimp [X]
    exact Nat.le_mul_of_pos_left T (by omega)
  have hperiod : (Q ^ 2) ^ (r + 1) ≤ X := by
    have hr : r + 1 = 2 * s := by dsimp [r]; omega
    calc
      _ = Q ^ (4 * s) := by rw [← pow_mul, hr, show 2 * (2 * s) = 4 * s by omega]
      _ ≤ Q ^ (4 * s + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ T := hT
      _ ≤ X := hXT
  let band (A B : ℕ) := (range X).filter (fun x => ∃ p ∈ Ioc A B, ∃ q : ℕ,
    x = p * q ∧ ∀ j : ℕ, 2 * (q % p ^ j) < p ^ j)
  let F := (range X).filter fun x =>
    M ≤ x % M + (k + 1) ∧ ∃ p q : ℕ, p.Prime ∧ Q < p ∧ p ≤ Q ^ 2 ∧
      x = p * q ∧ ∀ j : ℕ, 2 * (q % p ^ j) < p ^ j
  have hsub : F ⊆ band Q L ∪ band L (Q ^ 2) := by
    intro x hx
    obtain ⟨hx, _, p, q, _, hlow, hupp, heq, hd⟩ := mem_filter.mp hx
    by_cases hp : p ≤ L
    · exact mem_union_left _ (mem_filter.mpr ⟨hx, p, mem_Ioc.mpr ⟨hlow, hp⟩, q, heq, hd⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hx, p, mem_Ioc.mpr ⟨by omega, hupp⟩, q, heq, hd⟩)
  have hF₀ := (card_le_card hsub).trans (card_union_le _ _)
  have hF : (F.card : ℝ) ≤ ((band Q L).card : ℝ) + ((band L (Q ^ 2)).card : ℝ) := by
    exact_mod_cast hF₀
  have hlow : ((band Q L).card : ℝ) ≤ 2 * (X : ℝ) * (5 / 9 : ℝ) ^ r * (3 / 2 : ℝ) ^ s := by
    calc
      _ ≤ 2 * (X : ℝ) * (5 / 9 : ℝ) ^ r * (L : ℝ) / Q :=
        OMA.MiddleProduct.band_count X r Q L hQ ((Nat.pow_le_pow_left hL _).trans hperiod)
      _ = _ := by dsimp [L, Q]; push_cast; simp only [div_pow, mul_div_assoc]
  have hupp : ((band L (Q ^ 2)).card : ℝ) ≤ 2 * (X : ℝ) * (5 / 9 : ℝ) ^ r * (3 / 2 : ℝ) ^ s := by
    calc
      _ ≤ 2 * (X : ℝ) * (5 / 9 : ℝ) ^ r * (↑(Q ^ 2) : ℝ) / L :=
        OMA.MiddleProduct.band_count X r L (Q ^ 2) (hQ.trans hLQ) hperiod
      _ = 2 * (X : ℝ) * (5 / 9 : ℝ) ^ r * (4 / 3 : ℝ) ^ s := by
        rw [htop]
        dsimp [L]
        push_cast
        simp only [div_pow, mul_div_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by norm_num) (by norm_num : (4 / 3 : ℝ) ≤ 3 / 2) s) (by positivity)
  have hrate : 4 * (5 / 9 : ℝ) ^ r * (3 / 2 : ℝ) ^ s * (Q : ℝ) =
      (36 / 5 : ℝ) * (25 / 27 : ℝ) ^ s := by
    have hR : (5 / 9 : ℝ) ^ r = (9 / 5 : ℝ) * (25 / 81 : ℝ) ^ s := by
      have he : r + 1 = 2 * s := by dsimp [r]; omega
      have hp : (5 / 9 : ℝ) ^ (r + 1) = (25 / 81 : ℝ) ^ s := by
        rw [he, pow_mul]
        norm_num
      rw [pow_succ] at hp
      linarith
    rw [hR]
    dsimp [Q]
    push_cast
    calc
      _ = (36 / 5 : ℝ) * ((25 / 81 : ℝ) ^ s * (3 / 2 : ℝ) ^ s * (2 : ℝ) ^ s) := by ring
      _ = _ := by rw [← mul_pow, ← mul_pow]; norm_num
  have hc : (F.card : ℝ) ≤ 4 * (X : ℝ) * (5 / 9 : ℝ) ^ r * (3 / 2 : ℝ) ^ s := by
    linarith only [hF, hlow, hupp]
  have hmul : (F.card : ℝ) * (Q : ℝ) ≤ (T : ℝ) := by
    calc
      _ ≤ (4 * (X : ℝ) * (5 / 9 : ℝ) ^ r * (3 / 2 : ℝ) ^ s) * (Q : ℝ) := by gcongr
      _ = ((36 / 5 : ℝ) * M * (25 / 27 : ℝ) ^ s) * (T : ℝ) := by
        dsimp [X]
        push_cast
        rw [show (4 * ((M : ℝ) * T) * (5 / 9 : ℝ) ^ r *
          (3 / 2 : ℝ) ^ s) * (Q : ℝ) =
          ((M : ℝ) * T) * (4 * (5 / 9 : ℝ) ^ r * (3 / 2 : ℝ) ^ s * (Q : ℝ)) by ring, hrate]
        ring
      _ ≤ _ := by
        have h := ha s (le_trans (le_max_left _ _) hs)
        simpa using mul_le_mul_of_nonneg_right h.le (show (0 : ℝ) ≤ T by positivity)
  change F.card ≤ T / Q
  apply (Nat.le_div_iff_mul_le (show 0 < Q by omega)).mpr
  exact_mod_cast hmul
