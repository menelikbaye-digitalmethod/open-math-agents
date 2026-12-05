import OMAStatements.S_oeis_a352305
/-!
# A six-witness sieve and an analytic Goldbach convolution bound

The finite verification uses only small first summands. Past the cutoff the
Chebyshev estimate for proper prime powers separates the open lower bound on
the half-convolution of von Mangoldt's function from the count of prime pairs.

Credit: @perturbedmuffin
-/
namespace OMA.R_oeis_a352305_R2
open Finset OMA.S_oeis_a352305
open scoped ArithmeticFunction.vonMangoldt

/-- Finite sieve certificate with bounded smaller summands. -/
def H1 : Prop := ∀ n : ℕ, 188 < n → n < 100000000 → Even n →
    6 ≤ ((Finset.Icc 3 4096).filter
      (fun p => p < n-p ∧ p.Prime ∧ (n-p).Prime)).card

/-- A uniform lower bound for the unordered, off-diagonal von Mangoldt convolution. -/
def H2 : Prop := ∀ n : ℕ, 100000000 ≤ n → Even n →
    (n : ℝ)/4 ≤ ∑ p ∈ (Finset.range n).filter (fun p => p < n-p), Λ p * Λ (n-p)

lemma finite_sieve_count (h1 : H1) {n : ℕ} (hn : 188 < n)
    (hlim : n < 100000000) (he : Even n) : 6 ≤ numWays n := by
  apply (h1 n hn hlim he).trans
  apply Finset.card_le_card
  intro p hp
  obtain ⟨_,hlt,hp,hq⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp,hq,hlt⟩

lemma weighted_if_five {n : ℕ} (hn : 1 ≤ n) (hfive : numWays n = 5)
    (herr : ∑ p ∈ (Finset.range n).filter (fun p => p < n-p ∧ ¬(p.Prime ∧ (n-p).Prime)),
        Λ p * Λ (n-p) ≤ 2 * Real.sqrt n * (Real.log n)^2) :
    ∑ p ∈ (Finset.range n).filter (fun p => p < n-p), Λ p * Λ (n-p)
      ≤ (5 + 2 * Real.sqrt n) * (Real.log n)^2 := by
  classical
  let F := (Finset.range n).filter (fun p => p < n-p)
  let good := fun p : ℕ => p.Prime ∧ (n-p).Prime
  let W := fun p : ℕ => Λ p * Λ (n-p)
  have hc : (F.filter good).card = 5 := by
    simpa [F, good, Finset.filter_filter, and_comm, and_left_comm, and_assoc, numWays] using hfive
  have hlog : ∀ a : ℕ, a ≤ n → Λ a ≤ Real.log n := by
    intro a han
    by_cases ha : a=0
    · subst a
      simpa using Real.log_nonneg (show 1 ≤ (n : ℝ) by exact_mod_cast hn)
    · exact ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero ha) (by exact_mod_cast han))
  have hgood : ∑ p ∈ F.filter good, W p ≤ 5 * (Real.log n)^2 := by
    calc
      _ ≤ ∑ p ∈ F.filter good, (Real.log n)^2 := by
        apply Finset.sum_le_sum
        intro p hp
        have hp' := (Finset.mem_filter.mp hp).1
        have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hp').1
        exact (mul_le_mul (hlog p hlt.le) (hlog _ (Nat.sub_le _ _))
          ArithmeticFunction.vonMangoldt_nonneg
          (Real.log_nonneg (by exact_mod_cast hn))).trans_eq (sq _).symm
      _ = _ := by simp [hc]
  have hbad : ∑ p ∈ F.filter (fun p => ¬good p), W p ≤
      2 * Real.sqrt n * (Real.log n)^2 := by
    simpa [F, good, W, Finset.filter_filter] using herr
  have hsplit := Finset.sum_filter_add_sum_filter_not F good W
  change ∑ p ∈ F, W p ≤ _
  rw [← hsplit, add_mul]
  exact add_le_add hgood hbad

set_option maxRecDepth 10000 in
lemma ways188 : numWays 188 = 5 := by decide +kernel

lemma odd_ways_le_one {n : ℕ} (hn : Odd n) : numWays n ≤ 1 := by
  have htwo {p : ℕ} (hp : p ∈ (Finset.range n).filter
      (fun p => p.Prime ∧ (n-p).Prime ∧ p < n-p)) : p = 2 := by
    obtain ⟨_,hpp,hqp,hlt⟩ := Finset.mem_filter.mp hp
    obtain ⟨t,ht⟩ := hn
    rcases hpp.eq_two_or_odd with h | h
    · exact h
    · rcases hqp.eq_two_or_odd with hq | hq
      · have := hpp.two_le
        omega
      · omega
  exact Finset.card_le_one.mpr (fun p hp q hq => (htwo hp).trans (htwo hq).symm)



lemma goldbach_log_error {x : ℝ} (hx : 10^8 ≤ x) :
    (5+2*Real.sqrt x)*(Real.log x)^2 < x/4 := by
  have hx0 : 0 ≤ x := by linarith
  have hs : (10000:ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by norm_num at hx ⊢; exact hx)
  let y := Real.sqrt (Real.sqrt x)
  have hy : 100 ≤ y := Real.le_sqrt_of_sq_le (by norm_num; exact hs)
  have hy0 : 0 < y := by linarith
  have hlog100 : Real.log 100 ≤ 5 := by
    rw [show (100:ℝ) = 10^2 by norm_num, Real.log_pow, Real.log_ten_eq]
    push_cast
    linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
  have hbound := Real.log_le_sub_one_of_pos (show 0 < y/100 by positivity)
  rw [Real.log_div hy0.ne' (by norm_num)] at hbound
  have hlogy : Real.log y = Real.log x / 2 / 2 := by
    dsimp [y]
    rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt hx0]
  have hlogx : Real.log x ≤ y/5 := by linarith
  have hnonneg : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hsquare := pow_le_pow_left₀ hnonneg hlogx 2
  have hysq : y^2 = Real.sqrt x := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hlogsq : (Real.log x)^2 ≤ Real.sqrt x / 25 := by nlinarith only [hsquare,hysq]
  calc
    _ ≤ (5*Real.sqrt x)*(Real.sqrt x / 25) :=
      mul_le_mul (by linarith) hlogsq (sq_nonneg _) (by positivity)
    _ < x/4 := by nlinarith [Real.sq_sqrt hx0]

lemma goldbach_error (n : ℕ) (hn : 1 ≤ n) :
    ∑ p ∈ (range n).filter (fun p => p < n-p ∧ ¬ (p.Prime ∧ (n-p).Prime)),
      Λ p * Λ (n-p) ≤ 2 * Real.sqrt n * (Real.log n)^2 := by
  classical
  let S := (range n).filter (fun p => p < n-p ∧ ¬ (p.Prime ∧ (n-p).Prime))
  let B := (range (n+1)).filter (fun q => ¬ q.Prime)
  let g (p : ℕ) := if p.Prime then n-p else p
  have hS {p : ℕ} (hp : p ∈ S) : p < n ∧ p < n-p ∧ ¬ (p.Prime ∧ (n-p).Prime) := by
    simpa [S] using hp
  have hsub : S.image g ⊆ B := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    obtain ⟨hl,_,hb⟩ := hS hp
    by_cases ht : p.Prime
    · simpa [B,g,ht] using And.intro (show n-p < n+1 by omega) (fun hh => hb ⟨ht,hh⟩)
    · simpa [B,g,ht] using (show p < n+1 by omega)
  have hinj : Set.InjOn g (S : Set ℕ) := by
    intro p hp q hq he
    have hp' := hS hp
    have hq' := hS hq
    dsimp [g] at he
    split_ifs at he <;> omega
  have hL : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hm {p : ℕ} (hp : p ≤ n) : Λ p ≤ Real.log n := by
    by_cases h : p = 0
    · simpa [h] using hL
    · apply ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log ?_ ?_)
      · exact_mod_cast Nat.pos_of_ne_zero h
      · exact_mod_cast hp
  have ht := Chebyshev.psi_sub_theta_le (x := n) (by exact_mod_cast hn)
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast] at ht
  have hB : B = insert 0 ((Ioc 0 n).filter fun p : ℕ => ¬p.Prime) := by
    ext q
    by_cases hq : q = 0
    · subst q
      simp [B, Nat.not_prime_zero]
    · have hpos : 0 < q := Nat.pos_of_ne_zero hq
      simp [B,hq,hpos]
  have hsum : ∑ q ∈ B, Λ q ≤ 2 * Real.sqrt n * Real.log n := by
    rw [hB, sum_insert (by simp)]
    simpa using ht
  calc
    ∑ p ∈ S, Λ p * Λ (n-p) ≤ ∑ p ∈ S, Λ (g p) * Real.log n := by
      apply sum_le_sum
      intro p hp
      have h := hS hp
      by_cases hp' : p.Prime
      · rw [show g p = n-p by simp [g,hp'], mul_comm (Λ p)]
        exact mul_le_mul_of_nonneg_left (hm (by omega)) ArithmeticFunction.vonMangoldt_nonneg
      · rw [show g p = p by simp [g,hp']]
        exact mul_le_mul_of_nonneg_left (hm (by omega)) ArithmeticFunction.vonMangoldt_nonneg
    _ = (∑ q ∈ S.image g, Λ q) * Real.log n := by
      rw [sum_image hinj, sum_mul]
    _ ≤ (∑ q ∈ B, Λ q) * Real.log n :=
      mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ =>
        ArithmeticFunction.vonMangoldt_nonneg)) hL
    _ ≤ (2 * Real.sqrt n * Real.log n) * Real.log n := mul_le_mul_of_nonneg_right hsum hL
    _ = _ := by ring


theorem main : H1 → H2 → type_of% @OMA.S_oeis_a352305.main := by
  intro h1 h2
  refine ⟨ways188, ?_⟩
  intro n hn five
  by_cases he : Even n
  · by_cases hsmall : n < 100000000
    · have hs := finite_sieve_count h1 hn hsmall he
      omega
    · have hn1 : 1 ≤ n := by omega
      have htotal := weighted_if_five hn1 five (goldbach_error n hn1)
      have hlim := h2 n (by omega) he
      have hr : (10:ℝ)^8 ≤ n := by norm_num; exact_mod_cast (show 100000000 ≤ n by omega)
      exact (not_lt_of_ge (hlim.trans htotal)) (goldbach_log_error hr)
  · have hs := odd_ways_le_one (Nat.not_even_iff_odd.mp he)
    omega
end OMA.R_oeis_a352305_R2
