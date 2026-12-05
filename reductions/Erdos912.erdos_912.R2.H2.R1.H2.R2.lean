import OMAReductions.R_Erdos912_erdos_912_R2_H2_R1

/-!
# Occupied quotient bins from binomial moments

Inclusion-exclusion truncated after k terms approximates the count of nonempty
bins with additive error bounded by the next binomial moment. The first
remaining hypothesis concerns fixed tuple sizes. The second controls the error
from truncating inclusion-exclusion. Both concern primes with equal quotients. The moment approach was proposed
by Will Sawin at https://mathoverflow.net/a/413344.
-/

open Finset Filter
open scoped Topology

namespace OMA.R_Erdos912_erdos_912_R2_H2_R1_H2_R2

lemma alternatingError (m k : ℕ) :
    (1 : ℝ) - ∑ r ∈ range k, (-1 : ℝ)^r * ((m+1).choose (r+1) : ℝ) =
      (-1 : ℝ)^k * (m.choose k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [sum_range_succ, ← sub_sub, ih, Nat.choose_succ_succ', Nat.cast_add, pow_succ]
      ring

lemma binomialError (m k : ℕ) :
    |(if 0 < m then (1 : ℝ) else 0) -
      ∑ r ∈ range k, (-1 : ℝ)^r * (m.choose (r+1) : ℝ)| ≤ (m.choose (k+1) : ℝ) := by
  cases m with
  | zero => simp
  | succ m =>
      rw [if_pos (Nat.succ_pos _), alternatingError, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul, abs_of_nonneg (by positivity), Nat.choose_succ_succ, Nat.cast_add]
      exact le_add_of_nonneg_right (by positivity)

lemma occupancyError (B : Finset ℕ) (mult : ℕ → ℕ) (k : ℕ) :
    |((B.filter fun j => 0 < mult j).card : ℝ) -
      ∑ r ∈ range k, (-1 : ℝ)^r * ((∑ j ∈ B, (mult j).choose (r+1) : ℕ) : ℝ)| ≤
      ((∑ j ∈ B, (mult j).choose (k+1) : ℕ) : ℝ) := by
  have hcount : ((B.filter fun j => 0 < mult j).card : ℝ) =
      ∑ j ∈ B, if 0 < mult j then (1 : ℝ) else 0 := by
    rw [sum_boole]
  have hpoly :
      (∑ r ∈ range k, (-1 : ℝ)^r * ((∑ j ∈ B, (mult j).choose (r+1) : ℕ) : ℝ)) =
        ∑ j ∈ B, ∑ r ∈ range k, (-1 : ℝ)^r * ((mult j).choose (r+1) : ℝ) := by
    simp only [Nat.cast_sum, mul_sum]
    rw [sum_comm]
  rw [hcount, hpoly, ← sum_sub_distrib, Nat.cast_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => binomialError (mult j) k)

lemma windowImage (n : ℕ) (P : Finset ℕ) (condition : ℕ → Prop)
    [DecidablePred condition] :
    (P.image (fun p => n/p)).filter condition =
      ((range (n+1)).filter condition).filter fun j => 0 < (P.filter (fun p => n/p=j)).card := by
  ext j
  simp only [mem_filter, mem_image, mem_range, card_pos]
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, hj⟩
    exact ⟨⟨Nat.lt_succ_of_le (Nat.div_le_self _ _), hj⟩, ⟨p, mem_filter.mpr ⟨hp, rfl⟩⟩⟩
  · rintro ⟨⟨_, hj⟩, ⟨p,hp⟩⟩
    obtain ⟨hpP,he⟩ := mem_filter.mp hp
    exact ⟨⟨p,hpP,he⟩,hj⟩

/-- Each fixed-order binomial moment of the prime multiplicities has a limit. -/
def H1 : Prop :=
  ∀ M : ℕ, 1 ≤ M → ∀ r : ℕ, 1 ≤ r → ∃ b : ℝ, Tendsto (fun n : ℕ =>
    let Y := Real.sqrt ((n : ℝ)/Real.log n)
    let P := (range (n+1)).filter (fun p => p.Prime ∧ n < p*p)
    let W := (range (n+1)).filter (fun j : ℕ => Y < (j:ℝ) ∧ (j:ℝ) ≤ M*Y)
    ((∑ j ∈ W, ((P.filter (fun p => n/p=j)).card).choose r : ℕ) : ℝ) / Y) atTop (𝓝 b)

/-- Some positive-order binomial moment is eventually as small as prescribed. -/
def H2 : Prop :=
  ∀ M : ℕ, 1 ≤ M → ∀ ε : ℝ, 0 < ε → ∃ r : ℕ, 1 ≤ r ∧ ∀ᶠ n : ℕ in atTop,
    let Y := Real.sqrt ((n : ℝ)/Real.log n)
    let P := (range (n+1)).filter (fun p => p.Prime ∧ n < p*p)
    let W := (range (n+1)).filter (fun j : ℕ => Y < (j:ℝ) ∧ (j:ℝ) ≤ M*Y)
    ((∑ j ∈ W, ((P.filter (fun p => n/p=j)).card).choose r : ℕ) : ℝ) / Y ≤ ε

theorem main : H1 → H2 → OMA.R_Erdos912_erdos_912_R2_H2_R1.H2 := by
  intro moments small M hM
  let Y (n : ℕ) := Real.sqrt ((n : ℝ)/Real.log n)
  let P (n : ℕ) := (range (n+1)).filter (fun p => p.Prime ∧ n < p*p)
  let W (n : ℕ) := (range (n+1)).filter (fun j : ℕ => Y n < (j:ℝ) ∧ (j:ℝ) ≤ M*Y n)
  let mult (n j : ℕ) := ((P n).filter (fun p => n/p=j)).card
  let moment (r n : ℕ) : ℝ := ((∑ j ∈ W n, (mult n j).choose r : ℕ) : ℝ) / Y n
  let occ (n : ℕ) : ℝ :=
    ((((P n).image (fun p => n/p)).filter
      (fun j : ℕ => Y n < (j:ℝ) ∧ (j:ℝ) ≤ M*Y n)).card : ℝ) / Y n
  let approx (k n : ℕ) : ℝ := ∑ r ∈ range k, (-1 : ℝ)^r * moment (r+1) n
  have happrox (k n : ℕ) (hn : 2 ≤ n) : dist (occ n) (approx k n) ≤ moment (k+1) n := by
    have hy : 0 < Y n := Real.sqrt_pos.mpr
      (div_pos (by positivity) (Real.log_pos (by exact_mod_cast (show 1 < n by omega))))
    have bound := occupancyError (W n) (mult n) k
    dsimp [occ,approx,moment]
    rw [windowImage, Real.dist_eq]
    simp only [← mul_div_assoc, ← sum_div, ← sub_div, abs_div, abs_of_pos hy]
    exact div_le_div_of_nonneg_right bound hy.le
  change ∃ c : ℝ, Tendsto occ atTop (𝓝 c)
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨r,hr,hsmall⟩ := small M hM (ε/8) (by positivity)
  let k := r-1
  have hk : k+1 = r := by dsimp [k]; omega
  have havail (s : ℕ) : ∃ b : ℝ, Tendsto (moment (s+1)) atTop (𝓝 b) :=
    moments M hM (s+1) (by omega)
  choose c hc using havail
  have hlimit : Tendsto (approx k) atTop (𝓝 (∑ s ∈ range k, (-1 : ℝ)^s * c s)) := by
    exact tendsto_finsetSum _ (fun s _ => (hc s).const_mul _)
  obtain ⟨U,hU⟩ := Metric.tendsto_atTop.mp hlimit (ε/4) (by positivity)
  obtain ⟨V,hV⟩ := eventually_atTop.mp hsmall
  change ∀ n ≥ V, moment r n ≤ ε/8 at hV
  refine ⟨max (max U V) 2, ?_⟩
  intro n hn m hm
  have hleft := happrox k n (by omega)
  have hright := happrox k m (by omega)
  rw [hk] at hleft hright
  have hbN := hV n (by omega)
  have hbM := hV m (by omega)
  have hlN := hU n (by omega)
  have hlM := hU m (by omega)
  have d₁ := dist_triangle (occ n) (approx k n) (occ m)
  have d₂ := dist_triangle (approx k n) (approx k m) (occ m)
  have d₃ := dist_triangle (approx k n) (∑ s ∈ range k, (-1 : ℝ)^s * c s) (approx k m)
  rw [dist_comm (approx k m) (occ m)] at d₂
  rw [dist_comm (∑ s ∈ range k, (-1 : ℝ)^s * c s) (approx k m)] at d₃
  linarith

end OMA.R_Erdos912_erdos_912_R2_H2_R1_H2_R2

