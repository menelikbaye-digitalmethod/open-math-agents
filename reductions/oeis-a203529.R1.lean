import OMAStatements.S_oeis_a203529

/-!
The numerator valuation counts each pair once for every prime power dividing its sum.
Legendre's formula gives the denominator contribution at each power. This reduces
integrality to lower bounds on complementary residue pairs. The count at modulus
two follows from balancing the even and odd bins, leaving higher powers of two
and powers of odd primes.
-/

namespace OMA.R_oeis_a203529_R1

open Finset OMA.S_oeis_a203529

private theorem c_pos (i : ℕ) : 0 < c i := by
  have hinj : Function.Injective (fun j : ℕ => 2 * (j + 2)) := by
    intro x y h
    change 2 * (x + 2) = 2 * (y + 2) at h
    omega
  have hinf : (Set.ofPred fun j : ℕ => 0 < j ∧ ¬ j.Prime).Infinite :=
    (Set.infinite_range_of_injective hinj).mono (by
      rintro _ ⟨j, rfl⟩
      change 0 < 2 * (j + 2) ∧ ¬ (2 * (j + 2)).Prime
      refine ⟨by omega, ?_⟩
      intro hp
      rcases (Nat.dvd_prime hp).mp (dvd_mul_right 2 (j + 2)) with h | h <;> omega)
  exact (Nat.nth_mem_of_infinite hinf (i - 1)).1

private theorem pair_pos (i j : ℕ) : 0 < c i + c j :=
  Nat.add_pos_left (c_pos i) _

private theorem v_ne_zero (n : ℕ) : v n ≠ 0 := by
  unfold v
  exact Finset.prod_ne_zero_iff.mpr fun _ _ =>
    Finset.prod_ne_zero_iff.mpr fun i _ => (pair_pos i _).ne'

private theorem sf_ne_zero (n : ℕ) : sf n ≠ 0 := by
  unfold sf
  exact Finset.prod_ne_zero_iff.mpr fun j _ => Nat.factorial_ne_zero j

private theorem denominator_factorization {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime) :
    (sf (n - 1)).factorization p = ∑ r ∈ Ico 1 n, ∑ j ∈ range n, j / p ^ r := by
  let pPrime : Fact p.Prime := ⟨hp⟩
  rw [sf, Nat.sub_add_cancel hn, Nat.factorization_prod (fun j _ => Nat.factorial_ne_zero j),
    Finsupp.finsetSum_apply]
  calc
    _ = ∑ j ∈ range n, ∑ r ∈ Ico 1 n, j / p ^ r := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjlt := Finset.mem_range.mp hj
      have hpow : j < p ^ n := by
        have htwo : n < 2 ^ n := Nat.lt_two_pow_self
        exact (hjlt.trans htwo).trans_le (Nat.pow_le_pow_left hp.two_le n)
      have hlog : Nat.log p j < n := by
        by_cases hz : j = 0
        · subst j
          simp
          omega
        · exact (Nat.log_lt_iff_lt_pow hp.one_lt hz).mpr hpow
      rw [Nat.factorization_def _ hp, padicValNat_factorial hlog]
    _ = _ := Finset.sum_comm

private theorem count_powers_le_factorization (n x p : ℕ) (hp : p.Prime) (hx : x ≠ 0) :
    (∑ r ∈ Ico 1 n, if p ^ r ∣ x then 1 else 0) ≤ x.factorization p := by
  simp only [hp.pow_dvd_iff_le_factorization hx, Finset.sum_boole]
  have hsub : ((Ico 1 n).filter (fun r => r ≤ x.factorization p)) ⊆ Icc 1 (x.factorization p) := by
    intro r hr
    obtain ⟨hr1, hr2⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hr1).1, hr2⟩
  simpa using Finset.card_le_card hsub

private theorem numerator_factorization_lower_bound (n p : ℕ) (hp : p.Prime) :
    (∑ r ∈ Ico 1 n, ∑ j ∈ Icc 1 n, ∑ i ∈ Ico 1 j, if p ^ r ∣ c i + c j then 1 else 0) ≤
      (v n).factorization p := by
  calc
    _ = ∑ j ∈ Icc 1 n, ∑ i ∈ Ico 1 j, ∑ r ∈ Ico 1 n, if p ^ r ∣ c i + c j then 1 else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ ≤ ∑ j ∈ Icc 1 n, ∑ i ∈ Ico 1 j, (c i + c j).factorization p :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ =>
        count_powers_le_factorization n _ p hp (pair_pos i j).ne'
    _ = _ := by
      symm
      unfold v
      rw [Nat.factorization_prod (fun j _ =>
        Finset.prod_ne_zero_iff.mpr fun i _ => (pair_pos i j).ne'), Finsupp.finsetSum_apply]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Nat.factorization_prod (fun i _ => (pair_pos i j).ne'), Finsupp.finsetSum_apply]

private theorem twice_choose_two (n : ℕ) : 2 * n.choose 2 + n = n ^ 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    nlinarith

private theorem balanced_choose_floor (n : ℕ) :
    (∑ j ∈ range n, j / 2) = (n / 2).choose 2 + (n - n / 2).choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases he : n % 2 = 0
    · have hk : (n + 1) / 2 = n / 2 := by omega
      have hl : n + 1 - (n + 1) / 2 = (n - n / 2) + 1 := by omega
      have heq : n - n / 2 = n / 2 := by omega
      rw [hl, hk, heq, Nat.choose_succ_succ', Nat.choose_one_right, one_add_one_eq_two]
      omega
    · have hk : (n + 1) / 2 = n / 2 + 1 := by omega
      have hl : n + 1 - (n + 1) / 2 = n - n / 2 := by omega
      rw [hl, hk, Nat.choose_succ_succ', Nat.choose_one_right, one_add_one_eq_two]
      omega

private theorem balance_minimizes_choose {n e o : ℕ} (h : e + o = n) :
    (n / 2).choose 2 + (n - n / 2).choose 2 ≤ e.choose 2 + o.choose 2 := by
  let k := n / 2
  let l := n - k
  change k.choose 2 + l.choose 2 ≤ e.choose 2 + o.choose 2
  have hkl : e + o = k + l := by dsimp [k, l]; omega
  have hwidth : k ≤ l ∧ l ≤ k + 1 := by dsimp [k, l]; omega
  have hnonneg : (0 : ℤ) ≤ ((e : ℤ) - k) * ((e : ℤ) - l) := by
    rcases le_or_gt e k with he | he
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have hE := twice_choose_two e
  have hO := twice_choose_two o
  have hK := twice_choose_two k
  have hL := twice_choose_two l
  zify at hkl hE hO hK hL ⊢
  nlinarith

/-- The first power of two meets the pair-count requirement for every sequence. -/
theorem parity_count (a : ℕ → ℕ) (n : ℕ) :
    (∑ j ∈ range n, j / 2) ≤
      ∑ j ∈ Icc 1 n, ∑ i ∈ Ico 1 j, if 2 ∣ a i + a j then 1 else 0 := by
  let E := fun m : ℕ => ((Icc 1 m).filter (fun i => 2 ∣ a i)).card
  let O := fun m : ℕ => ((Icc 1 m).filter (fun i => ¬ 2 ∣ a i)).card
  let P := fun m : ℕ => ∑ j ∈ Icc 1 m, ∑ i ∈ Ico 1 j, if 2 ∣ a i + a j then 1 else 0
  have partition (m : ℕ) : E m + O m = m := by
    dsimp only [E, O]
    rw [Finset.card_filter_add_card_filter_not]
    simp
  have formula : ∀ m : ℕ, P m = (E m).choose 2 + (O m).choose 2 := by
    intro m
    induction m with
    | zero => simp [P, E, O]
    | succ m ih =>
      have hrs : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
        ext i
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hlast : Ico 1 (m + 1) = Icc 1 m := by
        ext i
        simp only [Finset.mem_Icc, Finset.mem_Ico]
        omega
      have hnot : m + 1 ∉ Icc 1 m := by
        simp only [Finset.mem_Icc, not_and]
        omega
      have step : P (m + 1) = P m + ∑ i ∈ Icc 1 m, if 2 ∣ a i + a (m + 1) then 1 else 0 := by
        simp only [P, hrs, Finset.sum_insert hnot, hlast, add_comm]
      by_cases he : 2 ∣ a (m + 1)
      · have hsum : (∑ i ∈ Icc 1 m, if 2 ∣ a i + a (m + 1) then 1 else 0) = E m := by
          calc
            _ = ∑ i ∈ Icc 1 m, if 2 ∣ a i then (1 : ℕ) else 0 := by
              apply Finset.sum_congr rfl
              intro i hi
              simp only [show (2 ∣ a i + a (m + 1)) ↔ 2 ∣ a i by omega]
            _ = _ := by simp [E]
        have eSucc : E (m + 1) = E m + 1 := by
          simp [E, hrs, Finset.filter_insert, he, hnot]
        have oSucc : O (m + 1) = O m := by
          have hd : ¬ a (m + 1) % 2 = 1 := by omega
          simp [O, hrs, Finset.filter_insert, hd]
        rw [step, hsum, ih, eSucc, oSucc, Nat.choose_succ_succ', Nat.choose_one_right, one_add_one_eq_two]
        omega
      · have hsum : (∑ i ∈ Icc 1 m, if 2 ∣ a i + a (m + 1) then 1 else 0) = O m := by
          calc
            _ = ∑ i ∈ Icc 1 m, if ¬2 ∣ a i then (1 : ℕ) else 0 := by
              apply Finset.sum_congr rfl
              intro i hi
              simp only [show (2 ∣ a i + a (m + 1)) ↔ ¬2 ∣ a i by omega]
            _ = _ := by simp [O]
        have eSucc : E (m + 1) = E m := by
          simp [E, hrs, Finset.filter_insert, he]
        have oSucc : O (m + 1) = O m + 1 := by
          have hd : a (m + 1) % 2 = 1 := by omega
          simp [O, hrs, Finset.filter_insert, hd, hnot]
        rw [step, hsum, ih, eSucc, oSucc, Nat.choose_succ_succ', Nat.choose_one_right, one_add_one_eq_two]
        omega
  change (∑ j ∈ range n, j / 2) ≤ P n
  rw [balanced_choose_floor, formula]
  exact balance_minimizes_choose (partition n)

/-- Pair-count lower bounds at powers of two beyond modulus two. -/
def H1 : Prop :=
  ∀ n r : ℕ, 1 ≤ n → 2 ≤ r → r < n →
    (∑ j ∈ range n, j / 2 ^ r) ≤
      ∑ j ∈ Icc 1 n, ∑ i ∈ Ico 1 j, if 2 ^ r ∣ c i + c j then 1 else 0

/-- Pair-count lower bounds at powers of odd primes. -/
def H2 : Prop :=
  ∀ n p r : ℕ, 1 ≤ n → p.Prime → 3 ≤ p → 1 ≤ r → r < n →
    (∑ j ∈ range n, j / p ^ r) ≤
      ∑ j ∈ Icc 1 n, ∑ i ∈ Ico 1 j, if p ^ r ∣ c i + c j then 1 else 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a203529.main := by
  intro two odd n hn
  apply (Nat.factorization_le_iff_dvd (sf_ne_zero _) (v_ne_zero _)).mp
  intro p
  by_cases hp : p.Prime
  · rw [denominator_factorization hn hp]
    refine le_trans (Finset.sum_le_sum ?_) (numerator_factorization_lower_bound n p hp)
    intro r hr
    obtain ⟨hr1, hrn⟩ := Finset.mem_Ico.mp hr
    by_cases htwo : p = 2
    · subst p
      by_cases hfirst : r = 1
      · subst r
        simpa only [pow_one] using parity_count c n
      · exact two n r hn (by omega) hrn
    · have hp2 := hp.two_le
      exact odd n p r hn hp (by omega) hr1 hrn
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    omega

end OMA.R_oeis_a203529_R1
