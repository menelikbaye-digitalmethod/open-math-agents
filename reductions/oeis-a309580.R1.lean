import OMAStatements.S_oeis_a309580

/-!
A Pell zero corresponds to a scalar power of the two-by-two recurrence
matrix over ZMod p. The catalogue's period is the order of that matrix.
This separates the finite-field classification from counting two disjoint
prime families. The proposed split-prime criterion concerns the order of
the eigenvalue 1 + sqrt(2).
-/

namespace OMA.R_oeis_a309580_R1

open OMA.S_oeis_a309580 Filter Finset
open scoped Topology Classical

private theorem pell_power (p k : ℕ) :
    ((!![0, 1; 1, 2] : Matrix (Fin 2) (Fin 2) (ZMod p)) ^ k) =
      !![(pell (k + 1) : ZMod p) - 2 * pell k, pell k;
         pell k, pell (k + 1)] := by
  induction k with
  | zero =>
    ext a b
    fin_cases a <;> fin_cases b <;> simp [pell]
  | succ k ih =>
    have hr : (pell (k + 2) : ZMod p) = 2 * (pell (k + 1) : ZMod p) + pell k := by
      simp [pell]
    rw [pow_succ', ih]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hr] <;> ring

private theorem matrix_order_pos (p : ℕ) (hp : p.Prime) :
    0 < orderOf (!![0, 1; 1, 2] : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  let M : Matrix (Fin 2) (Fin 2) (ZMod p) := !![0, 1; 1, 2]
  let D : Matrix (Fin 2) (Fin 2) (ZMod p) := !![-2, 1; 1, 0]
  have hd : M * D = 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [M, D, Matrix.mul_apply, Fin.sum_univ_two]
  have dg : D * M = 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [M, D, Matrix.mul_apply, Fin.sum_univ_two]
  let U : (Matrix (Fin 2) (Fin 2) (ZMod p))ˣ := ⟨M, D, hd, dg⟩
  obtain ⟨k, hk, he⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite U)
  apply orderOf_pos_iff.mpr
  exact isOfFinOrder_iff_pow_eq_one.mpr
    ⟨k, hk, by simpa [U, M] using congrArg Units.val he⟩

private theorem period_is_order (p : ℕ) (hp : p.Prime) :
    per p = orderOf (!![0, 1; 1, 2] : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
  let M : Matrix (Fin 2) (Fin 2) (ZMod p) := !![0, 1; 1, 2]
  have return_iff (k : ℕ) : M ^ k = 1 ↔
      pell k % p = 0 ∧ pell (k + 1) % p = 1 % p := by
    have ha : (pell k : ZMod p) = 0 ↔ pell k % p = 0 := by
      simpa only [Nat.cast_zero, Nat.zero_mod] using ZMod.natCast_eq_natCast_iff' (pell k) 0 p
    have hb : (pell (k + 1) : ZMod p) = 1 ↔ pell (k + 1) % p = 1 % p := by
      simpa only [Nat.cast_one] using ZMod.natCast_eq_natCast_iff' (pell (k + 1)) 1 p
    constructor
    · intro he
      have h01 := congrArg (fun T : Matrix (Fin 2) (Fin 2) (ZMod p) => T 0 1) he
      have h11 := congrArg (fun T : Matrix (Fin 2) (Fin 2) (ZMod p) => T 1 1) he
      rw [show M ^ k = _ from pell_power p k] at h01 h11
      exact ⟨ha.mp (by simpa [Matrix.one_apply] using h01),
        hb.mp (by simpa [Matrix.one_apply] using h11)⟩
    · rintro ⟨h0, h1⟩
      change ((!![0, 1; 1, 2] : Matrix (Fin 2) (Fin 2) (ZMod p)) ^ k) = 1
      rw [pell_power, ha.mpr h0, hb.mpr h1]
      ext a b
      fin_cases a <;> fin_cases b <;> simp
  unfold per
  change sInf _ = orderOf M
  apply IsLeast.csInf_eq
  refine ⟨⟨matrix_order_pos p hp, (return_iff _).mp (pow_orderOf_eq_one M)⟩, ?_⟩
  rintro k ⟨hk, he⟩
  exact Nat.le_of_dvd hk (orderOf_dvd_iff_pow_eq_one.mpr ((return_iff k).mpr he))

private theorem pell_zero_iff_scalar (p k : ℕ) :
    p ∣ pell k ↔ ∃ t : ZMod p,
      ((!![0, 1; 1, 2] : Matrix (Fin 2) (Fin 2) (ZMod p)) ^ k) = t • 1 := by
  rw [← ZMod.natCast_eq_zero_iff, pell_power]
  constructor
  · intro h
    refine ⟨(pell (k + 1) : ZMod p), ?_⟩
    rw [h]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.smul_apply]
  · rintro ⟨t, ht⟩
    have h := congrArg (fun T : Matrix (Fin 2) (Fin 2) (ZMod p) => T 0 1) ht
    simpa [Matrix.smul_apply, Matrix.one_apply] using h

private theorem one_zero_iff (p : ℕ) (hp : p.Prime) :
    zeros p = 1 ↔ ∀ k : ℕ,
      k < orderOf (!![0, 1; 1, 2] : Matrix (Fin 2) (Fin 2) (ZMod p)) →
      (∃ t : ZMod p,
        ((!![0, 1; 1, 2] : Matrix (Fin 2) (Fin 2) (ZMod p)) ^ k) = t • 1) → k = 0 := by
  rw [zeros, period_is_order p hp]
  let M : Matrix (Fin 2) (Fin 2) (ZMod p) := !![0, 1; 1, 2]
  let A := (range (orderOf M)).filter (fun k => p ∣ pell k)
  change A.card = 1 ↔ ∀ k : ℕ, k < orderOf M → (∃ t : ZMod p, M ^ k = t • 1) → k = 0
  have h0 : 0 ∈ A := mem_filter.mpr ⟨mem_range.mpr (matrix_order_pos p hp), by simp [pell]⟩
  constructor
  · intro hc k hk hs
    have hsub : ({0} : Finset ℕ) ⊆ A := singleton_subset_iff.mpr h0
    have he : ({0} : Finset ℕ) = A := Finset.eq_of_subset_of_card_le hsub (by simp [hc])
    have hm : k ∈ A := mem_filter.mpr ⟨mem_range.mpr hk, (pell_zero_iff_scalar p k).mpr hs⟩
    rw [← he] at hm
    exact mem_singleton.mp hm
  · intro hu
    have he : A = {0} := by
      ext k
      constructor
      · intro hm
        obtain ⟨hk, hz⟩ := mem_filter.mp hm
        exact mem_singleton.mpr (hu k (mem_range.mp hk) ((pell_zero_iff_scalar p k).mp hz))
      · intro hm
        obtain rfl := mem_singleton.mp hm
        exact h0
    simp [he]

/-- Classify the prime fields in which no nonidentity scalar matrix occurs
before the Pell recurrence matrix returns to the identity. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime →
    ((∀ k : ℕ, k < orderOf (!![0, 1; 1, 2] : Matrix (Fin 2) (Fin 2) (ZMod p)) →
      (∃ t : ZMod p,
        ((!![0, 1; 1, 2] : Matrix (Fin 2) (Fin 2) (ZMod p)) ^ k) = t • 1) → k = 0) ↔
    (p = 2 ∨ p % 8 = 7 ∨
      (p % 8 = 1 ∧ ∃ r : ZMod p, r ^ 2 = 2 ∧ ¬ 4 ∣ orderOf (1 + r))))

/-- The progression 7 mod 8 has relative prime density 1/4.
The prime 2 is included in the numerator as a single exceptional term. -/
def H2 : Prop :=
  Tendsto (fun N : ℕ =>
    (((range (N + 1)).filter (fun p => p.Prime ∧ (p = 2 ∨ p % 8 = 7))).card : ℝ) / tot N)
    atTop (𝓝 (1 / 4 : ℝ))

/-- The primes 1 mod 8 with an eigenvalue whose order is not divisible by four
have relative prime density 1/24. -/
def H3 : Prop :=
  Tendsto (fun N : ℕ => (((range (N + 1)).filter (fun p =>
    p.Prime ∧ p % 8 = 1 ∧ ∃ r : ZMod p, r ^ 2 = 2 ∧ ¬ 4 ∣ orderOf (1 + r))).card : ℝ) / tot N)
    atTop (𝓝 (1 / 24 : ℝ))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a309580.main := by
  intro classify seven one
  classical
  let A : ℕ → Finset ℕ := fun N => (range (N + 1)).filter (fun p => p.Prime ∧ (p = 2 ∨ p % 8 = 7))
  let B : ℕ → Finset ℕ := fun N => (range (N + 1)).filter (fun p =>
    p.Prime ∧ p % 8 = 1 ∧ ∃ r : ZMod p, r ^ 2 = 2 ∧ ¬ 4 ∣ orderOf (1 + r))
  have count_eq (N : ℕ) : cnt N = (A N).card + (B N).card := by
    have hd : Disjoint (A N) (B N) := by
      refine Finset.disjoint_left.mpr ?_
      intro p ha hb
      have ha' := (mem_filter.mp ha).2.2
      have hb' := (mem_filter.mp hb).2.2.1
      omega
    have hu : (range (N + 1)).filter (fun p => p.Prime ∧ zeros p = 1) = A N ∪ B N := by
      ext p
      simp only [A, B, mem_filter, mem_union]
      by_cases hp : p.Prime
      · rw [show zeros p = 1 ↔ _ from (one_zero_iff p hp).trans (classify p hp)]
        tauto
      · simp [hp]
    unfold cnt
    rw [hu, Finset.card_union_of_disjoint hd]
  have both : Tendsto (fun N : ℕ => ((A N).card : ℝ) / tot N + ((B N).card : ℝ) / tot N)
      atTop (𝓝 ((1 / 4 : ℝ) + 1 / 24)) := seven.add one
  convert both using 1
  · ext N
    rw [count_eq, Nat.cast_add, add_div]
  · norm_num

end OMA.R_oeis_a309580_R1
