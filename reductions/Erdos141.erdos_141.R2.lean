import FormalConjectures.ErdosProblems.«141»

/-! At fixed step, an additional intervening prime costs a factor of log X. -/

-- Credit: @perturbedmuffin
namespace OMA.R_Erdos141_erdos_141_R2

open Erdos141 Finset Filter Classical
open scoped Topology

/-- A fixed-step Hardy–Littlewood lower bound along arbitrarily large cutoffs.
The step is `k!`, which makes all primes up to `k` divide the step. -/
def H1 : Prop := ∀ k : ℕ, 3 ≤ k →
  ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, ∃ X : ℕ, N ≤ X ∧
    c * (X : ℝ) / (Real.log X)^k ≤
      (((range X).filter fun a => ∀ i < k, (a + i*k.factorial).Prime).card : ℝ)

/-- A fixed extra offset gives one more prime to the upper-bound sieve. -/
def H2 : Prop := ∀ k : ℕ, 3 ≤ k → ∀ j < (k-1)*k.factorial, ¬k.factorial ∣ j →
  ∃ C : ℝ, ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    (((range X).filter fun a =>
      (∀ i < k, (a+i*k.factorial).Prime) ∧ (a+j).Prime).card : ℝ) ≤
        C * (X : ℝ) / (Real.log X)^(k+1)

-- The consecutive-prime certificate follows @rickmanelius's accepted R1.

/-- If `q` is the next prime after the prime `p`, the prime count goes up by one. -/
lemma count_step {p q : ℕ} (hp : p.Prime) (hpq : p < q)
    (hgap : ∀ m, p < m → m < q → ¬ m.Prime) :
    Nat.count Nat.Prime q = Nat.count Nat.Prime p + 1 := by
  have h1 : Nat.count Nat.Prime (p + 1) = Nat.count Nat.Prime p + 1 := by
    rw [Nat.count_succ, if_pos hp]
  have h2 : Nat.count Nat.Prime q = Nat.count Nat.Prime (p + 1) +
      Nat.count (fun k => Nat.Prime (p + 1 + k)) (q - (p + 1)) := by
    rw [← Nat.count_add]
    congr 1
    omega
  have h3 : Nat.count (fun k => Nat.Prime (p + 1 + k)) (q - (p + 1)) = 0 := by
    rw [Nat.count_eq_card_filter_range, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k hk
    rw [Finset.mem_range] at hk
    exact hgap _ (by omega) (by omega)
  rw [h2, h1, h3]

/-- Certificate: `k` primes `p + n d` with only composites strictly between consecutive terms
are `k` consecutive primes in arithmetic progression. -/
lemma cpap {p d k : ℕ} (hd : 0 < d) (hprime : ∀ n < k, (p + n * d).Prime)
    (hgap : ∀ n, n + 1 < k → ∀ m, p + n * d < m → m < p + (n + 1) * d → ¬ m.Prime) :
    ∃ s : Set ℕ, s.IsAPAndPrimeProgressionOfLength k := by
  have hcount : ∀ n < k, Nat.count Nat.Prime (p + n * d) = Nat.count Nat.Prime p + n := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have hlt : p + n * d < p + (n + 1) * d := by nlinarith
      rw [count_step (hprime n (by omega)) hlt (hgap n hn), ih (by omega)]
      omega
  set s : Set ℕ := {x | ∃ n : ℕ, ∃ _ : (n : ℕ∞) < (k : ℕ∞), p + n • d = x} with hs
  have hinj : Function.Injective (fun n : ℕ => p + n * d) := by
    intro a b hab
    have : a * d = b * d := by simpa using hab
    exact Nat.eq_of_mul_eq_mul_right hd this
  have hsF : s = ((Finset.range k).image (fun n : ℕ => p + n * d) : Set ℕ) := by
    ext x
    simp only [hs, Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_range, Set.mem_image,
      Set.mem_Iio, smul_eq_mul, Nat.cast_lt]
    constructor
    · rintro ⟨n, hn, rfl⟩
      exact ⟨n, hn, rfl⟩
    · rintro ⟨n, hn, rfl⟩
      exact ⟨n, hn, rfl⟩
  have hcard : ENat.card s = (k : ℕ∞) := by
    rw [hsF]
    change Set.encard _ = _
    rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ hinj,
      Finset.card_range]
  refine ⟨s, ⟨p, d, hcard, rfl⟩, ⟨Nat.count Nat.Prime p, hcard, ?_⟩⟩
  ext x
  simp only [hs, Set.mem_ofPred_eq, smul_eq_mul]
  constructor
  · rintro ⟨n, hn, rfl⟩
    have hn' : n < k := by exact_mod_cast hn
    refine ⟨n, hn, ?_⟩
    rw [← hcount n hn', Nat.nth_count (hprime n hn')]
  · rintro ⟨n, hn, rfl⟩
    have hn' : n < k := by exact_mod_cast hn
    refine ⟨n, hn, ?_⟩
    rw [← hcount n hn', Nat.nth_count (hprime n hn')]

theorem main : H1 → H2 → type_of% @Erdos141.erdos_141 := by
  intro lower upper k hk
  let d := k.factorial
  have hd : 0 < d := Nat.factorial_pos k
  let offsets := (range ((k-1)*d)).filter fun j => ¬d ∣ j
  let starts (X : ℕ) := (range X).filter fun a => ∀ i < k, (a+i*d).Prime
  let withExtra (X : ℕ) (j : offsets) :=
    (range X).filter fun a => (∀ i < k, (a+i*d).Prime) ∧ (a+j.val).Prime
  let bad (X : ℕ) := offsets.attach.biUnion (withExtra X)
  obtain ⟨c, hc, hlower⟩ := lower k hk
  have hUpper (j : offsets) : ∃ C : ℝ, ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
      ((withExtra X j).card : ℝ) ≤ C * (X : ℝ) / (Real.log X)^(k+1) := by
    obtain ⟨hj, hnot⟩ := mem_filter.mp j.property
    exact upper k hk j.val (mem_range.mp hj) hnot
  choose C N hC using hUpper
  let total := ∑ j ∈ offsets.attach, C j
  have hlog : ∀ᶠ X : ℕ in atTop, total/c < Real.log X :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop _)
  obtain ⟨L, hL⟩ := eventually_atTop.mp hlog
  obtain ⟨X, hX, hXlower⟩ := hlower (max (max L (offsets.attach.sup N)) 2)
  have hXL : L ≤ X := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hX)
  have hXsup : offsets.attach.sup N ≤ X :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hX)
  have hX2 : 2 ≤ X := le_trans (le_max_right _ _) hX
  have hXpos : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hLogPos : 0 < Real.log X := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hbad : ((bad X).card : ℝ) ≤ total * (X : ℝ) / (Real.log X)^(k+1) := by
    calc
      _ ≤ ∑ j ∈ offsets.attach, ((withExtra X j).card : ℝ) := by
        exact_mod_cast (card_biUnion_le (s := offsets.attach) (t := withExtra X))
      _ ≤ ∑ j ∈ offsets.attach, C j * (X : ℝ) / (Real.log X)^(k+1) :=
        sum_le_sum fun j hj => hC j X (le_trans (le_sup hj) hXsup)
      _ = _ := by simp only [total, sum_mul, sum_div]
  have hs : total * (X : ℝ) / (Real.log X)^(k+1) <
      c * (X : ℝ) / (Real.log X)^k := by
    have hcoef : total < c * Real.log X := by
      simpa only [mul_comm] using (div_lt_iff₀ hc).mp (hL X hXL)
    apply (div_lt_div_iff₀ (pow_pos hLogPos _) (pow_pos hLogPos _)).mpr
    rw [pow_succ]
    calc
      _ = total * ((X : ℝ) * (Real.log X)^k) := by ring
      _ < (c * Real.log X) * ((X : ℝ) * (Real.log X)^k) :=
        mul_lt_mul_of_pos_right hcoef (mul_pos hXpos (pow_pos hLogPos _))
      _ = _ := by ring
  have hlt : (bad X).card < (starts X).card := by
    exact_mod_cast (hbad.trans_lt (hs.trans_le hXlower))
  have hgood : ∃ a ∈ starts X, a ∉ bad X := by
    by_contra! h
    exact (not_le_of_gt hlt) (card_le_card h)
  obtain ⟨a, ha, haNotBad⟩ := hgood
  have ha' := mem_filter.mp ha
  apply cpap hd ha'.2
  intro i hi m hlo hhi hm
  let j := m-a
  have hjEq : a+j=m := by dsimp [j]; omega
  have hjLo : i*d < j := by omega
  have hjHi : j < (i+1)*d := by omega
  have hjBound : j < (k-1)*d := hjHi.trans_le (Nat.mul_le_mul_right d (by omega))
  have hjNot : ¬d ∣ j := by
    rintro ⟨u, hu⟩
    rcases le_or_gt u i with hui | hiu
    · have h := Nat.mul_le_mul_right d hui
      rw [mul_comm u d, ← hu] at h
      omega
    · have h := Nat.mul_le_mul_right d (show i+1 ≤ u by omega)
      rw [mul_comm u d, ← hu] at h
      omega
  let z : offsets := ⟨j, mem_filter.mpr ⟨mem_range.mpr hjBound, hjNot⟩⟩
  apply haNotBad
  exact mem_biUnion.mpr ⟨z, mem_attach _ _, mem_filter.mpr ⟨ha'.1, ha'.2, hjEq ▸ hm⟩⟩

end OMA.R_Erdos141_erdos_141_R2
