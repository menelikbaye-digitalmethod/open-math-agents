import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R2
import Mathlib

/-!
# Sparse windows in Erdős problem 396

Write w = k + 1 and B = 2^s. Count endpoints n < X, with n > k, at which every
prime p > B dividing a term m of the window also divides the central binomial
coefficient of m. If B ≥ 2k + 1, every solution of the valuation inequalities
passes this test. Once X ≥ B^(4(2sw + 2s + 1)), at most (2w + 1)X/B endpoints
pass the test and fail those inequalities. At the first admissible X, the factor
1/B decays exponentially in the square root of log X for fixed w.

The new estimate uses an exact exponential moment for the number of lower-half
digits in a complete radix block. A carry shortage, a high power of a small
prime, and a square of a large prime account for all exceptional windows.
For the two remaining distribution questions, first count windows whose terms
satisfy p² ≤ 2m for every p > B dividing m. Then estimate the fraction of these
windows in which each cofactor m/p has an upper-half digit in base p.

The Kummer, square-divisor, and digit-recursion arguments adapt the existing
project contributions in commits ea2b990d74, a7f0fb57b5, and c7d78bc3fe.
-/

-- Credit: @davidiach
namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R2_H4_R2
open Finset
open scoped Classical

theorem grouped (g : ℕ → ℕ) (p A : ℕ) :
    (∑ n ∈ range (A*p), g n) = ∑ a ∈ range A, ∑ b ∈ range p, g (a*p+b) := by
  induction A with
  | zero => simp
  | succ A ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

theorem digitSum (p : ℕ) (b : ℕ) (hb : b ≤ p) :
    (∑ d ∈ range p, (if d < b then 2 else 1 : ℕ)) = p+b := by
  have he : (range p).filter (fun d => d < b) = range b := by
    ext d
    simp only [mem_filter, mem_range]
    omega
  have h (d : ℕ) : (if d < b then 2 else 1 : ℕ) = 1 + (if d < b then 1 else 0) := by
    split <;> rfl
  simp only [h, sum_add_distrib, Finset.sum_const, card_range, smul_eq_mul, mul_one,
    Finset.sum_boole, he, Nat.cast_id]

theorem moment (p b A : ℕ) (hp : 0 < p) (hb : b ≤ p) (r : ℕ) :
    (∑ n ∈ range (A*p^r), ∏ j ∈ range r,
      (if (n/p^j)%p < b then 2 else 1 : ℕ)) = A * (p+b)^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ p, ← Nat.mul_assoc, grouped]
    have hs (a d : ℕ) (hd : d < p) :
        (∏ j ∈ range (r+1), (if ((a*p+d)/p^j)%p < b then 2 else 1 : ℕ)) =
          (∏ j ∈ range r, (if (a/p^j)%p < b then 2 else 1 : ℕ)) *
            (if d < b then 2 else 1 : ℕ) := by
      rw [prod_range_succ']
      have hmod : (a*p+d)%p = d := by rw [Nat.mul_comm a p, Nat.mul_add_mod, Nat.mod_eq_of_lt hd]
      have hdiv : (a*p+d)/p = a := by rw [Nat.mul_comm a p, Nat.mul_add_div hp, Nat.div_eq_of_lt hd, add_zero]
      simp only [pow_zero, Nat.div_one, hmod]
      congr 1
      apply prod_congr rfl
      intro j hj
      rw [pow_succ' p j, ← Nat.div_div_eq_div_mul, hdiv]
    calc (∑ a ∈ range (A*p^r), ∑ d ∈ range p, ∏ j ∈ range (r+1),
            (if ((a*p+d)/p^j)%p < b then 2 else 1 : ℕ)) =
          ∑ a ∈ range (A*p^r), (∏ j ∈ range r, (if (a/p^j)%p < b then 2 else 1 : ℕ)) *
            (∑ d ∈ range p, (if d < b then 2 else 1 : ℕ)) := by
              apply sum_congr rfl
              intro a ha
              rw [mul_sum]
              exact sum_congr rfl (fun d hd => hs a d (mem_range.mp hd))
      _ = (∑ a ∈ range (A*p^r), ∏ j ∈ range r,
            (if (a/p^j)%p < b then 2 else 1 : ℕ)) * (p+b) := by
              rw [digitSum p b hb, sum_mul]
      _ = A * (p+b)^(r+1) := by rw [ih, pow_succ, Nat.mul_assoc]

lemma carry_sum (p n : ℕ) (hp : p.Prime) :
    (Nat.centralBinom n).factorization p =
      ∑ j ∈ Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ j - 2 * (n / p ^ j)) := by
  have intervals : Ico 1 (Nat.log p (n + n)).succ = Icc 1 (Nat.log p (n + n)) := by
    ext j
    simp only [mem_Ico, mem_Icc]
    omega
  rw [Nat.centralBinom, two_mul, Nat.factorization_choose' hp (Nat.lt_succ_self _), intervals]
  symm
  calc
    _ = ∑ j ∈ Icc 1 (Nat.log p (n + n)),
        (if p ^ j ≤ n % p ^ j + n % p ^ j then 1 else 0) := by
      apply sum_congr rfl
      intro j hj
      rw [Nat.add_div (pow_pos hp.pos _), two_mul]
      omega
    _ = _ := by rw [sum_boole, Nat.cast_id]

private lemma digit_mod_pow {p k j n : ℕ} (hp : 0 < p) (hjk : j < k) :
    (n / p ^ j) % p = ((n % p ^ k) / p ^ j) % p := by
  have hk : k = j + (k - j) := (Nat.add_sub_of_le (le_of_lt hjk)).symm
  have hdvd : p ^ j * p ∣ p ^ k := by
    have h1 : 1 ≤ k - j := by omega
    calc p ^ j * p = p ^ (j + 1) := (pow_succ p j).symm
      _ ∣ p ^ k := pow_dvd_pow p (by omega)
  obtain ⟨r, hr⟩ := hdvd
  have hdm := Nat.div_add_mod n (p ^ k)
  have hdiv : n / p ^ j = p * (r * (n / p ^ k)) + (n % p ^ k) / p ^ j := by
    have heq : n = p ^ j * (p * (r * (n / p ^ k))) + n % p ^ k := by
      have : p ^ k * (n / p ^ k) = p ^ j * (p * (r * (n / p ^ k))) := by rw [hr]; ring
      linarith
    conv_lhs => rw [heq]
    rw [Nat.mul_add_div (pow_pos hp j)]
  rw [hdiv, Nat.mul_add_mod]

private lemma carry_of_large_digit {p n j : ℕ} (hp : p.Prime)
    (hd : (p + 1) / 2 ≤ (n / p ^ j) % p) :
    j + 1 ∈ Finset.Icc 1 (Nat.log p (2 * n)) ∧
      1 ≤ (2 * n) / p ^ (j + 1) - 2 * (n / p ^ (j + 1)) := by
  set d := (n / p ^ j) % p
  have hp2 : 2 ≤ p := hp.two_le
  have h2d : p ≤ 2 * d := by omega
  have hd_pos : 1 ≤ d := by omega
  have hpj_pos : 0 < p ^ j := pow_pos hp.pos j
  have hpj1_pos : 0 < p ^ (j + 1) := pow_pos hp.pos (j + 1)
  have hrem_ge : d * p ^ j ≤ n % p ^ (j + 1) := by
    have hq : n % p ^ (j + 1) / p ^ j = d := by
      have hlt : n % p ^ (j + 1) / p ^ j < p := by
        rw [Nat.div_lt_iff_lt_mul hpj_pos]
        calc n % p ^ (j + 1) < p ^ (j + 1) := Nat.mod_lt n hpj1_pos
          _ = p * p ^ j := pow_succ' p j
      rw [← Nat.mod_eq_of_lt hlt, ← digit_mod_pow hp.pos (Nat.lt_succ_self j)]
    have hmul := Nat.div_mul_le_self (n % p ^ (j + 1)) (p ^ j)
    rwa [hq] at hmul
  have h2rem_ge : p ^ (j + 1) ≤ 2 * (n % p ^ (j + 1)) := by
    calc p ^ (j + 1) = p * p ^ j := pow_succ' p j
      _ ≤ (2 * d) * p ^ j := Nat.mul_le_mul_right (p ^ j) h2d
      _ = 2 * (d * p ^ j) := by ring
      _ ≤ 2 * (n % p ^ (j + 1)) := Nat.mul_le_mul_left 2 hrem_ge
  have hlog : j + 1 ≤ Nat.log p (2 * n) := by
    apply Nat.le_log_of_pow_le hp.one_lt
    have hle : n % p ^ (j + 1) ≤ n := Nat.mod_le n _
    omega
  have hdiv_ge : 2 * (n / p ^ (j + 1)) + 1 ≤ (2 * n) / p ^ (j + 1) := by
    rw [Nat.le_div_iff_mul_le hpj1_pos]
    have hdm := Nat.div_add_mod n (p ^ (j + 1))
    calc (2 * (n / p ^ (j + 1)) + 1) * p ^ (j + 1)
        = 2 * (p ^ (j + 1) * (n / p ^ (j + 1))) + p ^ (j + 1) := by ring
      _ ≤ 2 * (p ^ (j + 1) * (n / p ^ (j + 1))) + 2 * (n % p ^ (j + 1)) := by omega
      _ = 2 * (p ^ (j + 1) * (n / p ^ (j + 1)) + n % p ^ (j + 1)) := by ring
      _ = 2 * n := by rw [hdm]
  exact ⟨Finset.mem_Icc.mpr ⟨by omega, hlog⟩, by omega⟩

lemma large_digits_le_factorization {p n K : ℕ} (hp : p.Prime) :
    ((Finset.range K).filter (fun j => (p + 1) / 2 ≤ (n / p ^ j) % p)).card ≤
      (Nat.centralBinom n).factorization p := by
  rw [carry_sum p n hp]
  let S := (Finset.range K).filter (fun j => (p + 1) / 2 ≤ (n / p ^ j) % p)
  let T := S.image (fun j => j + 1)
  have hT_card : T.card = S.card :=
    Finset.card_image_of_injective S (fun _ _ h => Nat.succ.inj h)
  have hT_sub : T ⊆ Finset.Icc 1 (Nat.log p (2 * n)) := by
    intro u hu
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
    exact (carry_of_large_digit hp (Finset.mem_filter.mp hj).2).1
  calc S.card = T.card := hT_card.symm
    _ = ∑ _u ∈ T, 1 := by simp
    _ ≤ ∑ u ∈ T, ((2 * n) / p ^ u - 2 * (n / p ^ u)) := by
        apply Finset.sum_le_sum
        intro u hu
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
        exact (carry_of_large_digit hp (Finset.mem_filter.mp hj).2).2
    _ ≤ ∑ u ∈ Finset.Icc 1 (Nat.log p (2 * n)), ((2 * n) / p ^ u - 2 * (n / p ^ u)) :=
        Finset.sum_le_sum_of_subset hT_sub

theorem low_weight (r n p b : ℕ) :
    (∏ j ∈ range r, (if (n/p^j)%p < b then 2 else 1 : ℕ)) =
    2 ^ ((range r).filter fun j => (n/p^j)%p < b).card := by
  have h (j : ℕ) : (if (n/p^j)%p < b then 2 else 1 : ℕ) =
      2 ^ (if (n/p^j)%p < b then 1 else 0 : ℕ) := by split <;> rfl
  simp only [h, prod_pow_eq_pow_sum, sum_boole, Nat.cast_id]

theorem tail (p T r X : ℕ) (hp : p.Prime) :
    2^r * ((range X).filter fun n => (Nat.centralBinom n).factorization p < T).card ≤
      2^T * ((X/p^r+1) * (p+(p+1)/2)^r) := by
  let b := (p+1)/2
  let W (n : ℕ) := ∏ j ∈ range r, (if (n/p^j)%p < b then 2 else 1 : ℕ)
  let S := (range X).filter fun n => (Nat.centralBinom n).factorization p < T
  let A := X/p^r+1
  have hpx : 0 < p^r := pow_pos hp.pos _
  have hX : X ≤ A*p^r := by
    have hd := Nat.mod_lt X hpx
    have he := Nat.div_add_mod X (p^r)
    dsimp [A]; rw [Nat.add_mul, one_mul, Nat.mul_comm (X/p^r)]; omega
  have hsub : S ⊆ range (A*p^r) := fun _ hn =>
    mem_range.mpr (lt_of_lt_of_le (mem_range.mp (mem_filter.mp hn).1) hX)
  have hpoint (n) (hn : n ∈ S) : 2^r ≤ 2^T * W n := by
    have hval := (mem_filter.mp hn).2
    have hh := large_digits_le_factorization (n:=n) (K:=r) hp
    let lo := (range r).filter (fun j => (n/p^j)%p < b)
    let hi := (range r).filter (fun j => b ≤ (n/p^j)%p)
    have hc : lo.card + hi.card = r := by
      dsimp [lo, hi]
      simpa only [not_lt, card_range] using
        (Finset.card_filter_add_card_filter_not (s:=range r) (fun j => (n/p^j)%p < b))
    change hi.card ≤ _ at hh
    change 2^r ≤ 2^T * (∏ j ∈ range r, (if (n/p^j)%p < b then 2 else 1 : ℕ))
    rw [low_weight, ← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    change r ≤ T + lo.card
    omega
  calc 2^r * S.card = ∑ _n ∈ S, 2^r := by simp [mul_comm]
    _ ≤ ∑ n ∈ S, 2^T * W n := sum_le_sum hpoint
    _ ≤ ∑ n ∈ range (A*p^r), 2^T * W n := sum_le_sum_of_subset hsub
    _ = 2^T * (A*(p+b)^r) := by
      rw [← mul_sum]
      congr 1
      exact moment p b A hp.pos (by dsimp [b]; omega) r

theorem geometric_tail (p T r X : ℕ) (hp : p.Prime) (hscale : p^r ≤ X) :
    6^r * ((range X).filter fun n => (Nat.centralBinom n).factorization p < T).card ≤
      (2^(T+1) * X) * 5^r := by
  let b := (p+1)/2
  let M := p^r
  let A := X/M+1
  let c := ((range X).filter fun n => (Nat.centralBinom n).factorization p < T).card
  have ht : 2^r*c ≤ 2^T*(A*(p+b)^r) := tail p T r X hp
  have hcover : M*A ≤ 2*X := by
    dsimp [A]
    rw [Nat.mul_add, Nat.mul_one]
    have := Nat.mul_div_le X M
    change M ≤ X at hscale
    omega
  have hb : 3*(p+b) ≤ 5*p := by dsimp [b]; have := hp.two_le; omega
  have h := calc
    M*(6^r*c) = (3^r*M)*(2^r*c) := by
      rw [show (6:ℕ)=3*2 by decide, mul_pow]; ring
    _ ≤ (3^r*M)*(2^T*(A*(p+b)^r)) := Nat.mul_le_mul_left _ ht
    _ = (2^T*(M*A))*(3*(p+b))^r := by rw [mul_pow]; ring
    _ ≤ (2^T*(2*X))*(5*p)^r :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hcover) (Nat.pow_le_pow_left hb _)
    _ = M*((2^(T+1)*X)*5^r) := by dsimp [M]; rw [mul_pow, pow_succ]; ring
  exact Nat.le_of_mul_le_mul_left h (pow_pos hp.pos _)

theorem dyadic_tail (p T t X : ℕ) (hp : p.Prime)
    (hscale : p^(4*(T+t+1)) ≤ X) :
    2^t * ((range X).filter fun n => (Nat.centralBinom n).factorization p < T).card ≤ X := by
  let u := T+t+1
  let r := 4*u
  let c := ((range X).filter fun n => (Nat.centralBinom n).factorization p < T).card
  have hg : 6^r*c ≤ (2^(T+1)*X)*5^r := geometric_tail p T r X hp hscale
  have hdec : 2^u*5^r ≤ 6^r := by
    simpa only [r, pow_mul, mul_pow] using
      (Nat.pow_le_pow_left (by decide : 2*5^4 ≤ 6^4) u)
  have hh := calc
    (2^(T+1)*5^r)*(2^t*c) = (2^u*5^r)*c := by
      dsimp [u]
      rw [show T+t+1=T+1+t by omega, pow_add]
      ring
    _ ≤ 6^r*c := Nat.mul_le_mul_right _ hdec
    _ ≤ (2^(T+1)*X)*5^r := hg
    _ = (2^(T+1)*5^r)*X := by ring
  exact Nat.le_of_mul_le_mul_left hh (by positivity)

/-- A prime divisor of both a term and its central binomial coefficient continues
to divide the central binomial coefficients at the next fewer than p positions. -/
lemma prime_dvd_central_shift {p m : ℕ} (hp : p.Prime) (hm : p ∣ m)
    (hc : p ∣ Nat.centralBinom m) {i : ℕ} (hi : i < p) :
    p ∣ Nat.centralBinom (m + i) := by
  induction i with
  | zero => simpa using hc
  | succ i ih =>
    have hprod : p ∣ (m + i + 1) * Nat.centralBinom (m + i + 1) := by
      rw [Nat.succ_mul_centralBinom_succ]
      exact dvd_mul_of_dvd_right (ih (by omega)) _
    apply (hp.dvd_mul.mp hprod).resolve_left
    intro h
    have hd : p ∣ i + 1 := (Nat.dvd_add_right hm).mp (by simpa [Nat.add_assoc] using h)
    have := Nat.le_of_dvd (by omega : 0 < i + 1) hd
    omega

/-- One term of the square-divisor bound, with the floors kept throughout. -/
lemma square_quotient_step (X b : ℕ) (hb : 0 < b) :
    X / (b + 1) ^ 2 + X / (b + 1) ≤ X / b := by
  let q := X / (b + 1)
  have hq : q * (b + 1) ≤ X := Nat.div_mul_le_self _ _
  have hs : (q / (b + 1)) * b ≤ q := calc
    _ ≤ (q / (b + 1)) * (b + 1) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ q := Nat.div_mul_le_self _ _
  apply (Nat.le_div_iff_mul_le hb).2
  rw [pow_two, ← Nat.div_div_eq_div_mul]
  change (q / (b + 1) + q) * b ≤ X
  rw [Nat.add_mul]
  calc
    _ ≤ q + q * b := Nat.add_le_add_right hs _
    _ = q * (b + 1) := by ring
    _ ≤ X := hq

lemma square_quotient_tail (X B t : ℕ) (hB : 0 < B) :
    (∑ j ∈ range t, X / (B + j + 1) ^ 2) + X / (B + t) ≤ X / B := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ, Nat.add_assoc]
    exact (Nat.add_le_add_left (square_quotient_step X (B + t) (by omega)) _).trans ih

lemma shifted_multiples_bound (X i q : ℕ) :
    ((range X).filter (fun n => i < n ∧ q ∣ n - i)).card ≤ X / q := by
  let multiples := (Icc 1 (X / q)).image (fun z => i + q * z)
  have hsub : (range X).filter (fun n => i < n ∧ q ∣ n - i) ⊆ multiples := by
    intro n hn
    obtain ⟨hnX, hin, hd⟩ := mem_filter.mp hn
    have hnlt := mem_range.mp hnX
    obtain ⟨z, hz⟩ := hd
    have hp : 0 < q * z := by omega
    have hq : 0 < q := Nat.pos_of_mul_pos_right hp
    have hz0 : 0 < z := Nat.pos_of_mul_pos_left hp
    apply mem_image.mpr
    refine ⟨z, mem_Icc.mpr ⟨by omega, (Nat.le_div_iff_mul_le hq).mpr ?_⟩, by omega⟩
    rw [Nat.mul_comm]
    omega
  calc
    _ ≤ multiples.card := card_le_card hsub
    _ ≤ (Icc 1 (X / q)).card := card_image_le
    _ = _ := by simp [Nat.card_Icc]

lemma window_valuation_bound {k n p T : ℕ} (hkn : k < n)
    (hsmall : ∀ i ∈ range (k + 1), (n - i).factorization p ≤ T) :
    (Nat.factorial (k + 1)).factorization p + (Nat.choose n (k + 1)).factorization p ≤
      (k + 1) * T := by
  have hsum := OMA.R_Erdos396_erdos_396_R1_H2_R2.factorization_descFactorial_eq_sum
    (n := n) (m := k + 1) (by omega) p
  rw [Nat.descFactorial_eq_factorial_mul_choose,
    Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.choose_pos (by omega)).ne',
    Finsupp.coe_add, Pi.add_apply] at hsum
  rw [hsum]
  simpa using (sum_le_card_nsmul (range (k + 1)) (fun i => (n - i).factorization p) T hsmall)

/-- The union bound over all shifts and all possible square divisors above B. -/
lemma square_window_count {X : ℕ} (F : ℕ → ℕ → Finset ℕ)
    (hF : ∀ i q, (F i q).card ≤ X / q) (w B : ℕ) (hB : 0 < B) :
    ((range w).biUnion (fun i =>
      (range X).biUnion (fun j => F i ((B + j + 1) ^ 2)))).card ≤ w * (X / B) := by
  apply (card_biUnion_le_card_mul _ _ (X / B) ?_).trans_eq (by rw [card_range])
  intro i hi
  calc
    _ ≤ ∑ j ∈ range X, (F i ((B + j + 1) ^ 2)).card := card_biUnion_le
    _ ≤ ∑ j ∈ range X, X / (B + j + 1) ^ 2 := sum_le_sum (fun j _ => hF _ _)
    _ ≤ X / B := (Nat.le_add_right _ _).trans (square_quotient_tail X B X hB)

lemma high_power_window_count {X : ℕ} (F : ℕ → ℕ → Finset ℕ)
    (hF : ∀ i q, (F i q).card ≤ X / q) (w T : ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, 2 ≤ p) :
    (s.biUnion (fun p => (range w).biUnion (fun i => F i (p ^ T)))).card ≤
      s.card * (w * (X / 2 ^ T)) := by
  apply card_biUnion_le_card_mul
  intro p hp
  apply (card_biUnion_le_card_mul _ _ (X / 2 ^ T) ?_).trans_eq (by rw [card_range])
  intro i hi
  exact (hF _ _).trans (Nat.div_le_div_left (Nat.pow_le_pow_left (hs p hp) _) (by positivity))

/-- At an admissible dyadic scale, the number of large-prime-supported windows failing
the full valuation inequalities is at most (2w+1)X/B. -/
theorem window_exception (k s X : ℕ) (hwB : k+1 ≤ 2^s)
    (hscale : (2^s)^(4*((k+1)*(2*s)+2*s+1)) ≤ X) :
    let w := k+1
    let B := 2^s
    let C := (range X).filter fun n => k < n ∧ ∀ i ∈ range w, ∀ p : ℕ,
      p.Prime → B < p → p ∣ n-i → p ∣ Nat.centralBinom (n-i)
    let G := (range X).filter fun n => k < n ∧
      (∀ p : ℕ, p.Prime → p ≤ w → (Nat.factorial w).factorization p +
        (Nat.choose n w).factorization p ≤ (Nat.centralBinom n).factorization p) ∧
      (∀ p : ℕ, p.Prime → w < p → ∀ i : ℕ, i ≤ k →
        (n-i).factorization p ≤ (Nat.centralBinom n).factorization p)
    B*(C \ G).card ≤ (2*w+1)*X := by
  classical
  intro w B C G
  let T := 2*s
  let L := w*T
  let r := 4*(L+T+1)
  let primes := (Icc 1 B).filter Nat.Prime
  let multiples (i q : ℕ) := (range X).filter fun n => i < n ∧ q ∣ n-i
  let low := primes.biUnion fun p => (range X).filter fun n => (Nat.centralBinom n).factorization p < L
  let powers := primes.biUnion fun p => (range w).biUnion fun i => multiples i (p^T)
  let squares := (range w).biUnion fun i => (range X).biUnion fun j => multiples i ((B+j+1)^2)
  have hB : 0 < B := pow_pos (by decide) _
  have hw : 0 < w := Nat.succ_pos _
  have hB2 : B*B = 2^T := by dsimp [B,T]; rw [two_mul, pow_add]
  have hpCard : primes.card ≤ B := (card_filter_le _ _).trans_eq (by simp [Nat.card_Icc])
  have hprimes (p) (hp : p ∈ primes) : p.Prime := (mem_filter.mp hp).2
  have inPrimes {p : ℕ} (hp : p.Prime) (h : p ≤ B) : p ∈ primes :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.one_le,h⟩,hp⟩
  have hlow : low.card ≤ B*(X/2^T) := by
    apply (card_biUnion_le_card_mul _ _ (X/2^T) ?_).trans (Nat.mul_le_mul_right _ hpCard)
    intro p hp
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < 2^T)).mpr
    have h := (mem_Icc.mp (mem_filter.mp hp).1).2
    have hx : p^r ≤ X := (Nat.pow_le_pow_left h r).trans hscale
    simpa only [Nat.mul_comm] using dyadic_tail p L T X (hprimes p hp) hx
  have hpow : powers.card ≤ B*(w*(X/2^T)) :=
    (high_power_window_count multiples (shifted_multiples_bound X) w T primes
      (fun p hp => (hprimes p hp).two_le)).trans (Nat.mul_le_mul_right _ hpCard)
  have hsquare : squares.card ≤ w*(X/B) :=
    square_window_count multiples (shifted_multiples_bound X) w B hB
  have boundLow : B*low.card ≤ X := calc
    _ ≤ B*(B*(X/2^T)) := Nat.mul_le_mul_left _ hlow
    _ = 2^T*(X/2^T) := by rw [← Nat.mul_assoc, hB2]
    _ ≤ X := Nat.mul_div_le _ _
  have boundPower : B*powers.card ≤ w*X := calc
    _ ≤ B*(B*(w*(X/2^T))) := Nat.mul_le_mul_left _ hpow
    _ = w*(2^T*(X/2^T)) := by rw [← hB2]; ac_rfl
    _ ≤ w*X := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
  have boundSquare : B*squares.card ≤ w*X := calc
    _ ≤ B*(w*(X/B)) := Nat.mul_le_mul_left _ hsquare
    _ = w*(B*(X/B)) := by ac_rfl
    _ ≤ w*X := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
  have hsubset : C \ G ⊆ (low ∪ powers) ∪ squares := by
    intro n hn
    obtain ⟨hC,hG⟩ := mem_sdiff.mp hn
    obtain ⟨hnX,hkn,hsupport⟩ := mem_filter.mp hC
    have hnlt := mem_range.mp hnX
    by_contra hclean
    simp only [mem_union,not_or] at hclean
    obtain ⟨⟨noLow,noPower⟩,noSquare⟩ := hclean
    have enough (p) (hp : p ∈ primes) : L ≤ (Nat.centralBinom n).factorization p := by
      by_contra! h
      exact noLow (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hnX,h⟩⟩)
    have bounded (p) (hp : p ∈ primes) (i) (hi : i ∈ range w) :
        (n-i).factorization p ≤ T := by
      have ilt : i < k+1 := mem_range.mp hi
      by_contra! h
      have hd := ((hprimes p hp).pow_dvd_iff_le_factorization (by omega : n-i ≠ 0)).mpr h.le
      exact noPower (mem_biUnion.mpr ⟨p,hp,mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hnX,by omega,hd⟩⟩⟩)
    apply hG
    refine mem_filter.mpr ⟨hnX,hkn,?_,?_⟩
    · intro p hp hpk
      have hmem := inPrimes hp (hpk.trans hwB)
      exact (window_valuation_bound hkn (bounded p hmem)).trans (enough p hmem)
    · intro p hp hpk i hik
      have hi : i ∈ range w := mem_range.mpr (show i < k+1 by omega)
      by_cases hpB : p ≤ B
      · have hmem := inPrimes hp hpB
        have hTL : T ≤ L := by
          calc T = 1*T := (Nat.one_mul _).symm
               _ ≤ w*T := Nat.mul_le_mul_right _ hw
        exact ((bounded p hmem i hi).trans hTL).trans (enough p hmem)
      by_cases hd : p ∣ n-i
      · have hni : 0 < n-i := by omega
        have hpn := Nat.le_of_dvd hni hd
        have hstep : B+(p-(B+1))+1=p := by omega
        have hv : (n-i).factorization p ≤ 1 := by
          by_contra! h
          have hs := (hp.pow_dvd_iff_le_factorization hni.ne').mpr (show 2 ≤ _ by omega)
          apply noSquare (mem_biUnion.mpr ⟨i,hi,mem_biUnion.mpr ⟨p-(B+1),mem_range.mpr (by omega),?_⟩⟩)
          rw [hstep]
          exact mem_filter.mpr ⟨hnX,by omega,hs⟩
        have hdiv := prime_dvd_central_shift hp hd (hsupport i hi p hp (by omega) hd)
          (i:=i) (by omega)
        rw [Nat.sub_add_cancel (by omega : i ≤ n)] at hdiv
        exact hv.trans (hp.factorization_pos_of_dvd (Nat.centralBinom_pos n).ne' hdiv)
      · rw [Nat.factorization_eq_zero_of_not_dvd hd]
        exact Nat.zero_le _
  calc
    B*(C \ G).card ≤ B*((low ∪ powers) ∪ squares).card := Nat.mul_le_mul_left _ (card_le_card hsubset)
    _ ≤ B*(low.card+powers.card+squares.card) := by
      apply Nat.mul_le_mul_left
      exact (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    _ ≤ (2*w+1)*X := by rw [Nat.mul_add, Nat.mul_add, Nat.add_mul]; simp only [one_mul, Nat.mul_assoc]; omega

private theorem no_small_central {p a : ℕ} (hp : p.Prime) (ha : 2*a < p) :
    ¬ p ∣ a.centralBinom := by
  intro h
  have hd : a.centralBinom ∣ (2*a).factorial := by
    rw [← Nat.choose_mul_factorial_mul_factorial (show a ≤ 2*a by omega)]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  exact (Nat.not_le_of_lt ha) (hp.dvd_factorial.mp (h.trans hd))

theorem digit_rec {p a b : ℕ} (hp : p.Prime) (ha : a < p) :
    p ∣ (a+p*b).centralBinom ↔ p ≤ 2*a ∨ p ∣ b.centralBinom := by
  let : Fact p.Prime := ⟨hp⟩
  have h := (Choose.choose_modEq_choose_mod_mul_choose_div_nat
    (p := p) (n := 2*(a+p*b)) (k := a+p*b)).dvd_iff (dvd_refl p)
  rw [show 2*(a+p*b)=2*a+p*(2*b) by ring,
    Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha,
    Nat.add_mul_div_left _ _ hp.pos, Nat.add_mul_div_left _ _ hp.pos,
    Nat.div_eq_of_lt ha, zero_add] at h
  change p ∣ (2*(a+p*b)).choose (a+p*b) ↔ _
  rw [show 2*(a+p*b)=2*a+p*(2*b) by ring, h]
  by_cases hlow : 2*a < p
  · rw [Nat.mod_eq_of_lt hlow, Nat.div_eq_of_lt hlow, zero_add, hp.dvd_mul]
    exact or_congr (iff_of_false (no_small_central hp hlow) (by omega)) Iff.rfl
  · have hlt : 2*a%p<a := by
      rw [Nat.mod_eq_sub_mod (by omega)]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    simp [Nat.choose_eq_zero_of_lt hlt, show p ≤ 2*a by omega]

private theorem all_digits {p : ℕ} (hp : p.Prime) (u : ℕ) :
    (¬ p ∣ u.centralBinom) ↔ ∀ j : ℕ, 2*((u/p^j)%p)<p := by
  induction u using Nat.strong_induction_on with
  | h u ih =>
    by_cases hn : u=0
    · subst u
      simp [Nat.centralBinom, hp.not_dvd_one, hp.pos]
    · have hu := ih (u/p) (Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp.one_lt)
      have hrec := digit_rec (a := u%p) (b := u/p) hp (Nat.mod_lt u hp.pos)
      rw [Nat.mod_add_div] at hrec
      rw [hrec, not_or, hu]
      constructor
      · rintro ⟨h₀,hs⟩ (_|j)
        · simpa using Nat.lt_of_not_ge h₀
        · simpa [pow_succ', Nat.div_div_eq_div_mul] using hs j
      · intro h
        refine ⟨?_, fun j => ?_⟩
        · have := h 0
          simpa using Nat.not_le_of_lt (by simpa using this : 2*(u%p)<p)
        · simpa [pow_succ', Nat.div_div_eq_div_mul] using h (j+1)

theorem cofactor_digit {p m : ℕ} (hp : p.Prime) (hd : p ∣ m) :
    p ∣ m.centralBinom ↔ ∃ j : ℕ, p ≤ 2*((m/p/p^j)%p) := by
  obtain ⟨u,rfl⟩ := hd
  have he := digit_rec (a:=0) (b:=u) hp hp.pos
  have h0 : ¬p ≤ 2*0 := by have := hp.pos; omega
  rw [or_iff_right h0, zero_add] at he
  rw [he, Nat.mul_div_cancel_left _ hp.pos]
  by_cases h : p ∣ u.centralBinom
  · have hh := (all_digits hp u).not.mp (not_not.mpr h)
    push Not at hh
    exact iff_of_true h hh
  · have hh := (all_digits hp u).mp h
    exact iff_of_false h (by rintro ⟨j,hj⟩; have := hh j; omega)

theorem shift_back {p m i : ℕ} (hp : p.Prime) (hd : p ∣ m) (hi : 2*i < p) :
    p ∣ (m+i).centralBinom ↔ p ∣ m.centralBinom := by
  obtain ⟨u,rfl⟩ := hd
  have h0 := digit_rec (a:=0) (b:=u) hp hp.pos
  have h1 := digit_rec (a:=i) (b:=u) hp (by omega)
  simp only [zero_add, mul_zero, or_iff_right (show ¬p ≤ 0 by have := hp.pos; omega)] at h0
  rw [Nat.add_comm, h1, or_iff_right (by omega), h0]

/-- Every successful window satisfies the large-prime test at offsets less than
half the prime. The preceding count therefore bounds the full discrepancy. -/
theorem window_approximation (k s X : ℕ) (hkB : 2*k+1 ≤ 2^s)
    (hscale : (2^s)^(4*((k+1)*(2*s)+2*s+1)) ≤ X) :
    let w := k+1
    let B := 2^s
    let C := (range X).filter fun n => k < n ∧ ∀ i ∈ range w, ∀ p : ℕ,
      p.Prime → B < p → p ∣ n-i → p ∣ Nat.centralBinom (n-i)
    let G := (range X).filter fun n => k < n ∧
      (∀ p : ℕ, p.Prime → p ≤ w → (Nat.factorial w).factorization p +
        (Nat.choose n w).factorization p ≤ (Nat.centralBinom n).factorization p) ∧
      (∀ p : ℕ, p.Prime → w < p → ∀ i : ℕ, i ≤ k →
        (n-i).factorization p ≤ (Nat.centralBinom n).factorization p)
    G ⊆ C ∧ B*(C \ G).card ≤ (2*w+1)*X := by
  classical
  intro w B C G
  refine ⟨?_, window_exception k s X (by omega) hscale⟩
  intro n hn
  obtain ⟨hnX,hkn,_,large⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨hnX,hkn,?_⟩
  intro i hi p hp hbig hd
  have hiw : i < k+1 := mem_range.mp hi
  have hsmall : 2*i < p := by dsimp [B] at hbig; omega
  have hwp : w < p := by dsimp [B] at hbig; dsimp [w]; omega
  have hval := (hp.dvd_iff_one_le_factorization (by omega : n-i ≠ 0)).mp hd
  have hc := (hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero n)).mpr
    (hval.trans (large p hp hwp i (by omega)))
  apply (shift_back hp hd hsmall).mp
  rwa [Nat.sub_add_cancel (by omega : i ≤ n)]

theorem cofactor_square {p m : ℕ} (hp : p.Prime) (hd : p ∣ m)
    (h : p ∣ m.centralBinom) : p^2 ≤ 2*m := by
  obtain ⟨j, hj⟩ := (cofactor_digit hp hd).mp h
  have hle := (Nat.mod_le ((m/p)/p^j) p).trans (Nat.div_le_self _ _)
  have h1 : p ≤ 2*(m/p) := hj.trans (Nat.mul_le_mul_left _ hle)
  calc p^2 = p*p := pow_two _
    _ ≤ p*(2*(m/p)) := Nat.mul_le_mul_left _ h1
    _ = 2*(p*(m/p)) := by ring
    _ = 2*m := by rw [Nat.mul_div_cancel' hd]

/-- Smooth windows occur on dyadic scales in quantities exceeding any fixed
multiple of X/2^s. Only prime factors above the movable cutoff are tested. -/
def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∀ M A : ℕ, ∃ s X : ℕ, M ≤ s ∧ 2*k+1 ≤ 2^s ∧
    (2^s)^(4*((k+1)*(2*s)+2*s+1)) ≤ X ∧
    A*X < 2^s*((range X).filter fun n => k < n ∧ ∀ i ∈ range (k+1),
      ∀ p ∈ (n-i).primeFactors, 2^s < p → p^2 ≤ 2*(n-i)).card

/-- On scales with at least X/2^s smooth windows, a fixed fraction pass the
upper-half digit test for every prime cofactor above the cutoff. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ D M : ℕ, 0 < D ∧ ∀ s X : ℕ, M ≤ s → 2*k+1 ≤ 2^s →
    (2^s)^(4*((k+1)*(2*s)+2*s+1)) ≤ X →
    let smooth := (range X).filter fun n => k < n ∧ ∀ i ∈ range (k+1),
      ∀ p ∈ (n-i).primeFactors, 2^s < p → p^2 ≤ 2*(n-i)
    X ≤ 2^s*smooth.card → smooth.card ≤ D*(smooth.filter fun n =>
      ∀ i ∈ range (k+1), ∀ p ∈ (n-i).primeFactors, 2^s < p →
        ∃ j : ℕ, p ≤ 2*((((n-i)/p)/p^j)%p)).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R2.H4 := by
  classical
  intro h1 h2 _ _ _ _ _ k hk
  obtain ⟨D,M,hD,retain⟩ := h2 k hk
  let w := k+1
  obtain ⟨s,X,hs,hcut,hscale,hmany⟩ := h1 k hk M (D*(2*w+1))
  let B := 2^s
  let S := (range X).filter fun n => k < n ∧ ∀ i ∈ range w, ∀ p ∈ (n-i).primeFactors,
    B < p → p^2 ≤ 2*(n-i)
  let P := S.filter fun n => ∀ i ∈ range w, ∀ p ∈ (n-i).primeFactors, B < p →
    ∃ j : ℕ, p ≤ 2*((((n-i)/p)/p^j)%p)
  let C := (range X).filter fun n => k < n ∧ ∀ i ∈ range w, ∀ p : ℕ,
    p.Prime → B < p → p ∣ n-i → p ∣ Nat.centralBinom (n-i)
  let G := (range X).filter fun n => k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ w → (Nat.factorial w).factorization p +
      (Nat.choose n w).factorization p ≤ (Nat.centralBinom n).factorization p) ∧
    (∀ p : ℕ, p.Prime → w < p → ∀ i : ℕ, i ≤ k →
      (n-i).factorization p ≤ (Nat.centralBinom n).factorization p)
  change (D*(2*w+1))*X < B*S.card at hmany
  have hready : X ≤ B*S.card := by
    have hcoef : 1 ≤ D*(2*w+1) := Nat.mul_pos hD (by omega)
    exact (show X ≤ D*(2*w+1)*X by simpa using Nat.mul_le_mul_right X hcoef).trans hmany.le
  have hkeep : S.card ≤ D*P.card := retain s X hs hcut hscale hready
  have hsub : P ⊆ C := by
    intro n hn
    obtain ⟨hnS,hcheck⟩ := mem_filter.mp hn
    obtain ⟨hnX,hkn,_⟩ := mem_filter.mp hnS
    refine mem_filter.mpr ⟨hnX,hkn,?_⟩
    intro i hi p hp hbig hd
    have hiw : i < k+1 := mem_range.mp hi
    apply (cofactor_digit hp hd).mpr
    exact hcheck i hi p (Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩) hbig
  have heq : C = P := by
    apply Subset.antisymm ?_ hsub
    intro n hn
    obtain ⟨hnX,hkn,hsupport⟩ := mem_filter.mp hn
    have hdig (i) (hi : i ∈ range w) (p) (hp : p ∈ (n-i).primeFactors) (hbig : B < p) :
        p ∣ (n-i).centralBinom := by
      obtain ⟨hprime,hd,_⟩ := Nat.mem_primeFactors.mp hp
      exact hsupport i hi p hprime hbig hd
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hnX,hkn,?_⟩,?_⟩
    · intro i hi p hp hbig
      obtain ⟨hprime,hd,_⟩ := Nat.mem_primeFactors.mp hp
      exact cofactor_square hprime hd (hdig i hi p hp hbig)
    · intro i hi p hp hbig
      obtain ⟨hprime,hd,_⟩ := Nat.mem_primeFactors.mp hp
      exact (cofactor_digit hprime hd).mp (hdig i hi p hp hbig)
  have habund : (2*w+1)*X < B*C.card := by
    by_contra! h
    apply Nat.not_le_of_lt hmany
    calc B*S.card ≤ B*(D*P.card) := Nat.mul_le_mul_left _ hkeep
      _ = B*(D*C.card) := by rw [heq]
      _ = D*(B*C.card) := by ac_rfl
      _ ≤ D*((2*w+1)*X) := Nat.mul_le_mul_left _ h
      _ = (D*(2*w+1))*X := by ac_rfl
  have herr : B*(C \ G).card ≤ (2*w+1)*X := (window_approximation k s X hcut hscale).2
  have hex : G.Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    rw [hempty, sdiff_empty] at herr
    omega
  obtain ⟨n,hn⟩ := hex
  obtain ⟨_,hkn,small,large⟩ := mem_filter.mp hn
  refine ⟨n,hkn,?_,?_⟩
  · intro p hp hpk
    rw [← carry_sum p n hp]
    exact small p hp hpk
  · intro p hp hpk i hik
    rw [← carry_sum p n hp]
    exact large p hp hpk i hik

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R2_H4_R2
