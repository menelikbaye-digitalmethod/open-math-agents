import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1

-- Reduction Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R2.H2.R1.H1.R1 of step Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R2.H2.R1.H1
-- Credit: @Pixelstorm44

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H1_R1

open Finset
open scoped Classical

/-- The unordered prime pairs in the fourth-root to square-root window
have reciprocal mass bounded away from zero (a one-variable Mertens estimate). -/
def H1 : Prop :=
  ∃ Q₀ : ℕ, ∀ Q ≥ Q₀,
    let P := (Ioc Q (Q^2)).filter Nat.Prime
    1 ≤ 8 * ∑ a ∈ P, ∑ b ∈ P.filter (a < ·), (1 : ℚ) / (a*b)

/-- Lower correlation estimate on arbitrarily large dyadic blocks. The weight at
each shift counts unordered pairs of distinct prime divisors in the window.
Expanding the product gives a sum of simultaneous divisibility counts. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ D : ℕ, 0 < D ∧ ∀ M : ℕ, k + 1 < M → ∀ A : ℕ, ∃ Q L : ℕ,
    A ≤ Q ∧ 0 < L ∧ M * (2*L) = Q^4 ∧
    let P := (Ioc Q (Q^2)).filter Nat.Prime
    let mass := ∑ a ∈ P, ∑ b ∈ P.filter (a < ·), (1 : ℚ) / (a*b)
    let w := fun t => ∏ i ∈ range (k+1),
      (((M*(t+1)-1-i).primeFactors.filter (fun p => Q < p ∧ p ≤ Q^2)).card.choose 2)
    (L : ℚ) * mass^(k+1) ≤ (D : ℚ) * ((∑ t ∈ Ico L (2*L), w t : ℕ) : ℚ)

lemma window_card {Q y : ℕ} (hy : 0 < y) (h : y ≤ Q^4) :
    (y.primeFactors.filter (fun p => Q < p ∧ p ≤ Q^2)).card ≤ 3 := by
  let S := y.primeFactors.filter (fun p => Q < p ∧ p ≤ Q^2)
  change S.card ≤ 3
  by_contra! hc
  have hd : (∏ p ∈ S, p) ∣ y :=
    (Finset.prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd y)
  have hbound : (Q+1)^S.card ≤ ∏ p ∈ S, p := by
    calc
      _ = ∏ _p ∈ S, (Q+1) := by simp
      _ ≤ _ := Finset.prod_le_prod' fun p hp => (mem_filter.mp hp).2.1
  have hh := (Nat.pow_le_pow_right (by omega : 0 < Q+1) (by omega : 4 ≤ S.card)).trans
    (hbound.trans (Nat.le_of_dvd hy hd))
  nlinarith only [hh, h, Nat.zero_le Q, Nat.zero_le (Q^2), Nat.zero_le (Q^3)]

lemma window_smooth {Q y p : ℕ} (hy : 0 < y) (h : y ≤ Q^4)
    (hc : 1 < (y.primeFactors.filter (fun a => Q < a ∧ a ≤ Q^2)).card)
    (hp : p.Prime) (hd : p ∣ y) : p ≤ Q^2 := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hc
  obtain ⟨ham, haq, hau⟩ := mem_filter.mp ha
  obtain ⟨hbm, hbq, hbu⟩ := mem_filter.mp hb
  by_contra! hl
  have ha' := Nat.prime_of_mem_primeFactors ham
  have hb' := Nat.prime_of_mem_primeFactors hbm
  have hdab := Nat.Prime.dvd_mul_of_dvd_ne hab ha' hb'
    (Nat.dvd_of_mem_primeFactors ham) (Nat.dvd_of_mem_primeFactors hbm)
  have hcop : p.Coprime (a*b) := (Nat.Coprime.mul_right
    ((Nat.coprime_primes hp ha').mpr (by omega)) ((Nat.coprime_primes hp hb').mpr (by omega)))
  have hh := (Nat.le_of_dvd hy (hcop.mul_dvd_of_dvd_of_dvd hd hdab)).trans h
  have hab' : (Q+1)*(Q+1) ≤ a*b := Nat.mul_le_mul haq hbq
  have hh' := (Nat.mul_le_mul (by omega : Q^2+1 ≤ p) hab').trans hh
  nlinarith only [hh', Nat.zero_le Q, Nat.zero_le (Q^2), Nat.zero_le (Q^3)]

lemma block_bound {k M Q L B : ℕ} (hk : k+1 < M) (H : M*(2*L) = Q^4) :
    let w := fun t => ∏ i ∈ range (k+1),
      (((M*(t+1)-1-i).primeFactors.filter (fun p => Q < p ∧ p ≤ Q^2)).card.choose 2)
    let G := (range (2*L)).filter (fun t =>
      ∀ p : ℕ, p.Prime → B < p → ∀ i : ℕ, i ≤ k →
        (M*(t+1)-1) % p = i → p^2 ≤ 2*(M*(t+1)-1))
    ∑ t ∈ Ico L (2*L), w t ≤ 3^(k+1)*G.card := by
  intro w G
  have pt (t : ℕ) (ht : t ∈ Ico L (2*L)) :
      w t ≤ if t ∈ G then 3^(k+1) else 0 := by
    obtain ⟨hlo,hhi⟩ := mem_Ico.mp ht
    let n := M*(t+1)-1
    have hM : 0 < M := by omega
    have hnt : M ≤ M*(t+1) := Nat.le_mul_of_pos_right _ (by omega)
    have hn : n < Q^4 := by
      have := Nat.mul_le_mul_left M (by omega : t+1 ≤ 2*L)
      dsimp [n]; omega
    have hhalf : Q^4 ≤ 2*n := by
      have := Nat.mul_le_mul_left M hlo
      have hML : Q^4 = 2*(M*L) := by rw [← H]; ring
      dsimp [n]; rw [Nat.mul_add_one]; omega
    let S := fun i => (n-i).primeFactors.filter (fun p => Q < p ∧ p ≤ Q^2)
    have hpos (i : ℕ) (hi : i ≤ k) : 0 < n-i := by dsimp [n]; omega
    have hwt : w t = ∏ i ∈ range (k+1), (S i).card.choose 2 := rfl
    by_cases hw : w t = 0
    · simp [hw]
    have hgood : t ∈ G := by
      refine mem_filter.mpr ⟨mem_range.mpr hhi, ?_⟩
      intro p hp _ i hi hmod
      have hi' : i ∈ range (k+1) := mem_range.mpr (by omega)
      have hchoice : (S i).card.choose 2 ≠ 0 := by
        intro hz
        exact hw (hwt.trans (Finset.prod_eq_zero hi' hz))
      have hc : 1 < (S i).card := by
        by_contra! hs
        exact hchoice (Nat.choose_eq_zero_of_lt (by omega))
      have hd : p ∣ n-i := by
        change n % p = i at hmod
        refine ⟨n / p, ?_⟩
        have := Nat.mod_add_div n p
        omega
      have hpq := window_smooth (hpos i hi) (by omega : n-i ≤ Q^4) hc hp hd
      exact (calc p^2 ≤ (Q^2)^2 := Nat.pow_le_pow_left hpq _
                  _ = Q^4 := by ring
                  _ ≤ 2*n := hhalf)
    rw [if_pos hgood, hwt]
    calc
      _ ≤ ∏ _i ∈ range (k+1), 3 := by
        apply Finset.prod_le_prod'
        intro i hi
        exact (Nat.choose_le_choose 2 (window_card (hpos i (by simpa using hi)) (by omega))).trans
          (by decide : Nat.choose 3 2 ≤ 3)
      _ = _ := by simp
  calc
    _ ≤ ∑ t ∈ Ico L (2*L), (if t ∈ G then 3^(k+1) else 0) := Finset.sum_le_sum pt
    _ = ((Ico L (2*L)).filter (· ∈ G)).card * 3^(k+1) := by rw [← Finset.sum_filter]; simp
    _ ≤ _ := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (Finset.card_le_card fun _ h => (mem_filter.mp h).2)


theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1.H1 := by
  intro hmass hcorr k
  classical
  obtain ⟨Q₀,hQ₀⟩ := hmass
  obtain ⟨D,hD,hblocks⟩ := hcorr k
  let r := k+1
  let C := D*8^r*3^r
  let B := 16*r*C
  have hr : 0 < r := by dsimp [r]; omega
  have hC : 0 < C := by dsimp [C]; positivity
  have hB2 : 2 ≤ B := by dsimp [B]; nlinarith [Nat.mul_pos hr hC]
  have hBk : 2*k ≤ B := by dsimp [B, r]; nlinarith [Nat.le_mul_of_pos_right (k+1) hC]
  refine ⟨B,hB2,hBk,?_⟩
  intro M hk _
  obtain ⟨Q,L,hA,hL,H,hcount⟩ := hblocks M hk (Q₀ + B*M + 2)
  let P := (Ioc Q (Q^2)).filter Nat.Prime
  let m := ∑ a ∈ P, ∑ b ∈ P.filter (a < ·), (1 : ℚ) / (a*b)
  let w := fun t => ∏ i ∈ range (k+1),
    (((M*(t+1)-1-i).primeFactors.filter (fun p => Q < p ∧ p ≤ Q^2)).card.choose 2)
  let W := ∑ t ∈ Ico L (2*L), w t
  let G := (range (2*L)).filter (fun t =>
    ∀ p : ℕ, p.Prime → B < p → ∀ i : ℕ, i ≤ k →
      (M*(t+1)-1) % p = i → p^2 ≤ 2*(M*(t+1)-1))
  change (L : ℚ)*m^r ≤ (D : ℚ)*(W : ℚ) at hcount
  have hm : 1 ≤ 8*m := hQ₀ Q (by omega)
  have hpow : (1:ℚ) ≤ 8^r*m^r := by
    simpa only [one_pow, mul_pow] using pow_le_pow_left₀ (by norm_num : (0:ℚ) ≤ 1) hm r
  have hrat : (L : ℚ) ≤ (D : ℚ)*8^r*(W : ℚ) := by
    have a := mul_le_mul_of_nonneg_left hpow (show (0:ℚ) ≤ L by positivity)
    have b := mul_le_mul_of_nonneg_left hcount (show (0:ℚ) ≤ 8^r by positivity)
    linarith only [a,b]
  have hnat : L ≤ D*8^r*W := by exact_mod_cast hrat
  have hw : W ≤ 3^r*G.card := block_bound hk H
  have hLG : L ≤ C*G.card := by
    dsimp [C]
    rw [Nat.mul_assoc]
    exact hnat.trans (Nat.mul_le_mul_left _ hw)
  refine ⟨2*L, ?_⟩
  have hs : Nat.sqrt (M*(2*L)) = Q^2 := by rw [H, show Q^4 = (Q^2)^2 by ring, Nat.sqrt_eq']
  rw [hs]
  change 2*r*(2*L/B+Q^2+1) < G.card
  have hM : 0 < M := by omega
  have hQ : 2 ≤ Q := by omega
  have hQsq : 0 < Q^2 := by positivity
  have hcube : Q^2+1 ≤ Q^2*Q := by
    calc
      _ ≤ Q^2*2 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ hQ
  have hsmall : B*(Q^2+1) ≤ 2*L := by
    refine Nat.le_of_mul_le_mul_left ?_ hM
    calc
      M*(B*(Q^2+1)) = (B*M)*(Q^2+1) := by ring
      _ ≤ Q*(Q^2*Q) := Nat.mul_le_mul (by omega) hcube
      _ = M*(2*L) := by rw [H]; ring
  have hdiv := Nat.div_mul_le_self (2*L) B
  have hbudget : B*(2*L/B+Q^2+1) ≤ 4*L := by nlinarith only [hsmall,hdiv]
  by_contra! hbad
  have hh := hLG.trans (Nat.mul_le_mul_left C hbad)
  change (16*r*C)*(2*L/B+Q^2+1) ≤ 4*L at hbudget
  nlinarith only [hh,hbudget,hL]

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H1_R1
