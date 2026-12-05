import OMAStatements.S_oeis_a211337
import Mathlib

namespace OMA.A211337Proof

open Filter Topology Finset MeasureTheory Complex
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-! ### Section 1: Combinatorial decomposition via squarefree * cube -/

def c1 (N : ℕ) : ℕ := ((Finset.Icc 1 N).filter (fun k => k.divisors.card % 3 = 1)).card
def c2 (N : ℕ) : ℕ := ((Finset.Icc 1 N).filter (fun k => k.divisors.card % 3 = 2)).card
def sqfreeCount (X : ℕ) : ℕ := ((Finset.Icc 1 X).filter Squarefree).card
def mertens (X : ℕ) : ℝ := ∑ m ∈ Finset.Icc 1 X, (μ m : ℝ)
noncomputable def zeta3 : ℝ := ∑' n : ℕ, 1 / ((n + 1 : ℕ) : ℝ) ^ 3

lemma sum_Icc_one_eq_sum_range {α : Type*} [AddCommMonoid α] (f : ℕ → α) (N : ℕ) :
    ∑ d ∈ Finset.Icc 1 N, f d = ∑ n ∈ Finset.range N, f (n + 1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hset : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hset, Finset.sum_insert (by simp), add_comm]

lemma primeFactors_card_eq_cardFactors_of_squarefree {m : ℕ} (hm : Squarefree m) :
    m.primeFactors.card = ArithmeticFunction.cardFactors m := by
  rw [ArithmeticFunction.cardFactors_apply, Nat.primeFactors]
  exact List.toFinset_card_of_nodup ((Nat.squarefree_iff_nodup_primeFactorsList hm.ne_zero).mp hm)

lemma card_divisors_zmod_three_of_sqfree_mul_cube {m d : ℕ} (hm : Squarefree m) (hd : 0 < d) :
    ((m * d ^ 3).divisors.card : ZMod 3) = (μ m : ZMod 3) := by
  have hm0 : m ≠ 0 := hm.ne_zero
  have hd3 : d ^ 3 ≠ 0 := pow_ne_zero 3 hd.ne'
  have hk0 : m * d ^ 3 ≠ 0 := mul_ne_zero hm0 hd3
  rw [Nat.card_divisors hk0, Nat.cast_prod]
  have hsub : m.primeFactors ⊆ (m * d ^ 3).primeFactors :=
    Nat.primeFactors_mono (dvd_mul_right m (d ^ 3)) hk0
  have hfact : ∀ p, (m * d ^ 3).factorization p = m.factorization p + 3 * d.factorization p := by
    intro p
    rw [Nat.factorization_mul hm0 hd3, Nat.factorization_pow]
    simp
  have hprod : ∏ p ∈ (m * d ^ 3).primeFactors, (((m * d ^ 3).factorization p + 1 : ℕ) : ZMod 3) =
      ∏ p ∈ m.primeFactors, (-1 : ZMod 3) := by
    rw [← Finset.prod_subset hsub]
    · refine Finset.prod_congr rfl fun p hp => ?_
      rw [hfact p]
      have hle : m.factorization p ≤ 1 := (Nat.squarefree_iff_factorization_le_one hm0).mp hm p
      have hpos : 0 < m.factorization p :=
        Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) hm0
          (Nat.dvd_of_mem_primeFactors hp)
      have heq : m.factorization p = 1 := by omega
      rw [heq]
      push_cast
      have h3 : (3 : ZMod 3) = 0 := by decide
      rw [h3, zero_mul, add_zero]
      decide
    · intro p _ hp
      rw [hfact p]
      have hzero : m.factorization p = 0 := by
        rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
        exact hp
      rw [hzero, zero_add]
      push_cast
      have h3 : (3 : ZMod 3) = 0 := by decide
      rw [h3, zero_mul, zero_add]
  rw [hprod, Finset.prod_const, primeFactors_card_eq_cardFactors_of_squarefree hm,
    ArithmeticFunction.moebius_apply_of_squarefree hm]
  push_cast
  rfl

lemma nat_mod_three_eq_one_iff_zmod (a : ℕ) : a % 3 = 1 ↔ (a : ZMod 3) = 1 := by
  have h := Nat.div_add_mod a 3
  have hlt : a % 3 < 3 := Nat.mod_lt a (by decide)
  have hz : (a : ZMod 3) = ((a % 3 : ℕ) : ZMod 3) := by
    conv_lhs => rw [← h]
    push_cast
    have h3 : (3 : ZMod 3) = 0 := by decide
    rw [h3, zero_mul, zero_add]
  rw [hz]
  interval_cases (a % 3) <;> decide

lemma nat_mod_three_eq_two_iff_zmod (a : ℕ) : a % 3 = 2 ↔ (a : ZMod 3) = -1 := by
  have h := Nat.div_add_mod a 3
  have hlt : a % 3 < 3 := Nat.mod_lt a (by decide)
  have hz : (a : ZMod 3) = ((a % 3 : ℕ) : ZMod 3) := by
    conv_lhs => rw [← h]
    push_cast
    have h3 : (3 : ZMod 3) = 0 := by decide
    rw [h3, zero_mul, zero_add]
  rw [hz]
  interval_cases (a % 3) <;> decide

lemma card_divisors_mod_three_of_sqfree_mul_cube_cases {m d : ℕ} (hm : Squarefree m) (hd : 0 < d) :
    ((m * d ^ 3).divisors.card % 3 = 1 ↔ μ m = 1) ∧
    ((m * d ^ 3).divisors.card % 3 = 2 ↔ μ m = -1) := by
  have hz := card_divisors_zmod_three_of_sqfree_mul_cube hm hd
  have hne : μ m ≠ 0 := ArithmeticFunction.moebius_ne_zero_iff_squarefree.mpr hm
  have hor := ArithmeticFunction.moebius_ne_zero_iff_eq_or.mp hne
  rw [nat_mod_three_eq_one_iff_zmod, nat_mod_three_eq_two_iff_zmod, hz]
  rcases hor with h | h
  · rw [h]; norm_num; decide
  · rw [h]; norm_num; decide

lemma sqfree_mul_cube_injective {m₁ d₁ m₂ d₂ : ℕ}
    (hm₁ : Squarefree m₁) (hd₁ : 0 < d₁) (hm₂ : Squarefree m₂) (hd₂ : 0 < d₂)
    (heq : m₁ * d₁ ^ 3 = m₂ * d₂ ^ 3) : m₁ = m₂ ∧ d₁ = d₂ := by
  have hf : ∀ p, m₁.factorization p + 3 * d₁.factorization p =
      m₂.factorization p + 3 * d₂.factorization p := by
    intro p
    have := congr_arg (fun n => n.factorization p) heq
    rw [Nat.factorization_mul hm₁.ne_zero (pow_ne_zero 3 hd₁.ne'),
      Nat.factorization_mul hm₂.ne_zero (pow_ne_zero 3 hd₂.ne'),
      Nat.factorization_pow, Nat.factorization_pow] at this
    simpa using this
  have hmf : m₁.factorization = m₂.factorization := by
    ext p
    have h1 := (Nat.squarefree_iff_factorization_le_one hm₁.ne_zero).mp hm₁ p
    have h2 := (Nat.squarefree_iff_factorization_le_one hm₂.ne_zero).mp hm₂ p
    have h3 := hf p
    omega
  have hdf : d₁.factorization = d₂.factorization := by
    ext p
    have h1 := (Nat.squarefree_iff_factorization_le_one hm₁.ne_zero).mp hm₁ p
    have h2 := (Nat.squarefree_iff_factorization_le_one hm₂.ne_zero).mp hm₂ p
    have h3 := hf p
    omega
  exact ⟨Nat.eq_of_factorization_eq hm₁.ne_zero hm₂.ne_zero (fun p => congr_fun (congr_arg DFunLike.coe hmf) p),
    Nat.eq_of_factorization_eq hd₁.ne' hd₂.ne' (fun p => congr_fun (congr_arg DFunLike.coe hdf) p)⟩

lemma squarefree_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has]
    have ha : a.Prime := hS a (Finset.mem_insert_self a s)
    have hs : ∀ p ∈ s, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      exact (ha.coprime_iff_not_dvd).mpr fun hdvd =>
        has (((Nat.prime_dvd_prime_iff_eq ha (hs p hp)).mp hdvd) ▸ hp)
    exact (Nat.squarefree_mul hcop).mpr ⟨ha.squarefree, ih hs⟩

lemma exists_sqfree_mul_cube_of_divisors_mod_three_ne_zero {k : ℕ} (hk : 0 < k)
    (hmod : k.divisors.card % 3 ≠ 0) :
    ∃ d m : ℕ, 0 < d ∧ Squarefree m ∧ m * d ^ 3 = k := by
  have hk0 : k ≠ 0 := hk.ne'
  have hnotdvd : ¬ (3 ∣ k.divisors.card) := fun h => hmod (Nat.mod_eq_zero_of_dvd h)
  have hle1 : ∀ p ∈ k.primeFactors, k.factorization p % 3 ≤ 1 := by
    intro p hp
    have hdvd : k.factorization p + 1 ∣ k.divisors.card := by
      rw [Nat.card_divisors hk0]
      exact Finset.dvd_prod_of_mem _ hp
    have hnd : ¬ (3 ∣ k.factorization p + 1) := fun h => hnotdvd (dvd_trans h hdvd)
    omega
  let m : ℕ := ∏ p ∈ k.primeFactors.filter (fun p => k.factorization p % 3 = 1), p
  let d : ℕ := ∏ p ∈ k.primeFactors, p ^ (k.factorization p / 3)
  refine ⟨d, m, ?_, ?_, ?_⟩
  · exact Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  · refine squarefree_prod_primes _ fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  · have hm_eq : m = ∏ p ∈ k.primeFactors, p ^ (k.factorization p % 3) := by
      dsimp only [m]
      rw [← Finset.prod_subset (Finset.filter_subset (fun p => k.factorization p % 3 = 1) k.primeFactors)]
      · refine Finset.prod_congr rfl fun p hp => ?_
        rw [(Finset.mem_filter.mp hp).2, pow_one]
      · intro p hp hnot
        have hlt := hle1 p hp
        have hne : k.factorization p % 3 ≠ 1 := fun h => hnot (Finset.mem_filter.mpr ⟨hp, h⟩)
        have h0 : k.factorization p % 3 = 0 := by omega
        rw [h0, pow_zero]
    rw [hm_eq, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    have hcomb : ∀ p ∈ k.primeFactors,
        p ^ (k.factorization p % 3) * (p ^ (k.factorization p / 3)) ^ 3 = p ^ (k.factorization p) := by
      intro p _
      rw [← pow_mul, ← pow_add, mul_comm, Nat.mod_add_div]
    rw [Finset.prod_congr rfl hcomb]
    exact Nat.prod_factorization_pow_eq_self hk0

lemma sum_filter_divisors_mod_three_ne_zero {α : Type*} [AddCommMonoid α] (N : ℕ)
    (g : ℕ → α) :
    ∑ k ∈ (Finset.Icc 1 N).filter (fun k => k.divisors.card % 3 ≠ 0), g k =
      ∑ d ∈ Finset.Icc 1 N, ∑ m ∈ (Finset.Icc 1 (N / d ^ 3)).filter Squarefree, g (m * d ^ 3) := by
  have hsig : ∑ d ∈ Finset.Icc 1 N, ∑ m ∈ (Finset.Icc 1 (N / d ^ 3)).filter Squarefree, g (m * d ^ 3) =
      ∑ p ∈ (Finset.Icc 1 N).sigma (fun d => (Finset.Icc 1 (N / d ^ 3)).filter Squarefree), g (p.2 * p.1 ^ 3) := by
    rw [Finset.sum_sigma']
  rw [hsig]
  symm
  refine Finset.sum_nbij (fun p => p.2 * p.1 ^ 3) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨hd, hm⟩
    rcases Finset.mem_filter.mp hm with ⟨hmI, hmsq⟩
    have hd1 : 1 ≤ p.1 := (Finset.mem_Icc.mp hd).1
    have hd0 : 0 < p.1 := by omega
    have hm1 : 1 ≤ p.2 := (Finset.mem_Icc.mp hmI).1
    have hmd : p.2 * p.1 ^ 3 ≤ N := (Nat.le_div_iff_mul_le (pow_pos hd0 3)).mp (Finset.mem_Icc.mp hmI).2
    have h1 : 1 ≤ p.2 * p.1 ^ 3 := Nat.mul_pos hm1 (pow_pos hd0 3)
    have hcases := card_divisors_mod_three_of_sqfree_mul_cube_cases hmsq hd0
    have hne : μ p.2 ≠ 0 := ArithmeticFunction.moebius_ne_zero_iff_squarefree.mpr hmsq
    have hmod : (p.2 * p.1 ^ 3).divisors.card % 3 ≠ 0 := by
      rcases ArithmeticFunction.moebius_ne_zero_iff_eq_or.mp hne with h1' | h2'
      · rw [hcases.1.mpr h1']; decide
      · rw [hcases.2.mpr h2']; decide
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, hmd⟩, hmod⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    rcases Finset.mem_sigma.mp hp₁ with ⟨hd₁, hm₁⟩
    rcases Finset.mem_sigma.mp hp₂ with ⟨hd₂, hm₂⟩
    have h1 : 0 < p₁.1 := by have := (Finset.mem_Icc.mp hd₁).1; omega
    have h2 : 0 < p₂.1 := by have := (Finset.mem_Icc.mp hd₂).1; omega
    have hinj := sqfree_mul_cube_injective (Finset.mem_filter.mp hm₁).2 h1
      (Finset.mem_filter.mp hm₂).2 h2 heq
    cases p₁; cases p₂; simp_all
  · intro k hk
    rcases Finset.mem_filter.mp hk with ⟨hkI, hmod⟩
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hkI).1
    have hkN : k ≤ N := (Finset.mem_Icc.mp hkI).2
    obtain ⟨d, m, hd0, hmsq, heq⟩ := exists_sqfree_mul_cube_of_divisors_mod_three_ne_zero hk1 hmod
    refine ⟨⟨d, m⟩, ?_, heq⟩
    refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
    · refine Finset.mem_Icc.mpr ⟨hd0, ?_⟩
      have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hmsq.ne_zero
      have hd_le_d3 : d ≤ d ^ 3 := Nat.le_self_pow (by decide) d
      have hd3_le : d ^ 3 ≤ m * d ^ 3 := Nat.le_mul_of_pos_left _ hm1
      exact (hd_le_d3.trans hd3_le).trans (heq.le.trans hkN)
    · refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hmsq.ne_zero, ?_⟩, hmsq⟩
      exact (Nat.le_div_iff_mul_le (pow_pos hd0 3)).mpr (heq.le.trans hkN)

lemma c1_add_c2 (N : ℕ) : c1 N + c2 N = ∑ d ∈ Finset.Icc 1 N, sqfreeCount (N / d ^ 3) := by
  have hpart : ((Finset.Icc 1 N).filter (fun k => k.divisors.card % 3 ≠ 0)).card = c1 N + c2 N := by
    have hunion : (Finset.Icc 1 N).filter (fun k => k.divisors.card % 3 ≠ 0) =
        ((Finset.Icc 1 N).filter (fun k => k.divisors.card % 3 = 1)) ∪
        ((Finset.Icc 1 N).filter (fun k => k.divisors.card % 3 = 2)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hk, hne⟩
        have hlt : k.divisors.card % 3 < 3 := Nat.mod_lt _ (by decide)
        by_cases h1 : k.divisors.card % 3 = 1
        · exact Or.inl ⟨hk, h1⟩
        · exact Or.inr ⟨hk, by omega⟩
      · rintro (⟨hk, h1⟩ | ⟨hk, h2⟩)
        · exact ⟨hk, by omega⟩
        · exact ⟨hk, by omega⟩
    have hdisj : Disjoint ((Finset.Icc 1 N).filter (fun k => k.divisors.card % 3 = 1))
        ((Finset.Icc 1 N).filter (fun k => k.divisors.card % 3 = 2)) := by
      rw [Finset.disjoint_filter]
      intro k _ h1 h2; omega
    rw [hunion, Finset.card_union_of_disjoint hdisj]; rfl
  rw [← hpart]
  have := sum_filter_divisors_mod_three_ne_zero N (fun _ => (1 : ℕ))
  simpa [sqfreeCount] using this

lemma c1_sub_c2 (N : ℕ) :
    (c1 N : ℝ) - (c2 N : ℝ) = ∑ d ∈ Finset.Icc 1 N, mertens (N / d ^ 3) := by
  let g : ℕ → ℝ := fun k => if k.divisors.card % 3 = 1 then 1 else if k.divisors.card % 3 = 2 then -1 else 0
  have hlhs : ∑ k ∈ (Finset.Icc 1 N).filter (fun k => k.divisors.card % 3 ≠ 0), g k =
      (c1 N : ℝ) - (c2 N : ℝ) := by
    have h1 : ∀ k ∈ (Finset.Icc 1 N).filter (fun k => k.divisors.card % 3 ≠ 0),
        g k = (if k.divisors.card % 3 = 1 then (1 : ℝ) else 0) -
              (if k.divisors.card % 3 = 2 then (1 : ℝ) else 0) := by
      intro k _
      dsimp only [g]
      split_ifs <;> try omega
      all_goals ring
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib]
    have hs1 : ∑ k ∈ (Finset.Icc 1 N).filter (fun k => k.divisors.card % 3 ≠ 0),
        (if k.divisors.card % 3 = 1 then (1 : ℝ) else 0) = (c1 N : ℝ) := by
      rw [← Finset.sum_filter, Finset.filter_filter]
      have : (Finset.Icc 1 N).filter (fun k => k.divisors.card % 3 ≠ 0 ∧ k.divisors.card % 3 = 1) =
          (Finset.Icc 1 N).filter (fun k => k.divisors.card % 3 = 1) := by
        ext k; simp only [Finset.mem_filter]
        exact ⟨fun ⟨h, _, h1⟩ => ⟨h, h1⟩, fun ⟨h, h1⟩ => ⟨h, by omega, h1⟩⟩
      rw [this]; simp [c1]
    have hs2 : ∑ k ∈ (Finset.Icc 1 N).filter (fun k => k.divisors.card % 3 ≠ 0),
        (if k.divisors.card % 3 = 2 then (1 : ℝ) else 0) = (c2 N : ℝ) := by
      rw [← Finset.sum_filter, Finset.filter_filter]
      have : (Finset.Icc 1 N).filter (fun k => k.divisors.card % 3 ≠ 0 ∧ k.divisors.card % 3 = 2) =
          (Finset.Icc 1 N).filter (fun k => k.divisors.card % 3 = 2) := by
        ext k; simp only [Finset.mem_filter]
        exact ⟨fun ⟨h, _, h2⟩ => ⟨h, h2⟩, fun ⟨h, h2⟩ => ⟨h, by omega, h2⟩⟩
      rw [this]; simp [c2]
    rw [hs1, hs2]
  rw [← hlhs, sum_filter_divisors_mod_three_ne_zero N g]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd0 : 0 < d := (Finset.mem_Icc.mp hd).1
  have hinner : ∑ m ∈ (Finset.Icc 1 (N / d ^ 3)).filter Squarefree, g (m * d ^ 3) =
      ∑ m ∈ (Finset.Icc 1 (N / d ^ 3)).filter Squarefree, (μ m : ℝ) := by
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmsq : Squarefree m := (Finset.mem_filter.mp hm).2
    have hcases := card_divisors_mod_three_of_sqfree_mul_cube_cases hmsq hd0
    have hne : μ m ≠ 0 := ArithmeticFunction.moebius_ne_zero_iff_squarefree.mpr hmsq
    dsimp only [g]
    rcases ArithmeticFunction.moebius_ne_zero_iff_eq_or.mp hne with h1 | h2
    · rw [h1, if_pos (hcases.1.mpr h1)]; norm_num
    · have hmod2 := hcases.2.mpr h2
      rw [h2, if_neg (by omega), if_pos hmod2]; norm_num
  rw [hinner]
  dsimp only [mertens]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs with hmsq
  · rfl
  · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hmsq]

/-! ### Section 2: Elementary squarefree density and cube-weighted summation -/

lemma sum_sq_dvd_moebius {m X : ℕ} (hm : 0 < m) (hmX : m ≤ X) :
    ∑ j ∈ (Finset.Icc 1 (Nat.sqrt X)).filter (fun j => j ^ 2 ∣ m), μ j =
      if Squarefree m then 1 else 0 := by
  let r : ℕ := ∏ p ∈ m.primeFactors, p ^ (m.factorization p / 2)
  have hr0 : r ≠ 0 := (Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _).ne'
  have hr_fact : ∀ p, r.factorization p = m.factorization p / 2 := by
    intro p
    dsimp only [r]
    rw [Nat.factorization_prod (fun q hq => (pow_pos (Nat.prime_of_mem_primeFactors hq).pos _).ne')]
    simp only [Finsupp.finsetSum_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    by_cases hp : p ∈ m.primeFactors
    · rw [Finset.sum_eq_single p]
      · rw [(Nat.prime_of_mem_primeFactors hp).factorization_self, mul_one]
      · intro q hq hqp
        rw [(Nat.prime_of_mem_primeFactors hq).factorization, Finsupp.single_apply, if_neg hqp, mul_zero]
      · intro h; exact absurd hp h
    · have hzero : m.factorization p = 0 := by
        rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact hp
      rw [hzero, Nat.zero_div]
      refine Finset.sum_eq_zero fun q hq => ?_
      have hqp : q ≠ p := fun h => hp (h ▸ hq)
      have hq' := Nat.prime_of_mem_primeFactors hq
      rw [hq'.factorization, Finsupp.single_apply, if_neg hqp, mul_zero]
  have hset : (Finset.Icc 1 (Nat.sqrt X)).filter (fun j => j ^ 2 ∣ m) = r.divisors := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hj1, _⟩, hdvd⟩
      refine ⟨?_, hr0⟩
      rw [← Nat.factorization_le_iff_dvd (by omega) hr0]
      intro p
      rw [hr_fact p]
      have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 (by omega)) hm.ne').mpr hdvd p
      rw [Nat.factorization_pow] at hle
      simp only [Finsupp.smul_apply, smul_eq_mul] at hle
      omega
    · rintro ⟨hdvd, _⟩
      have hj0 : j ≠ 0 := ne_zero_of_dvd_ne_zero hr0 hdvd
      have hj2 : j ^ 2 ∣ m := by
        rw [← Nat.factorization_le_iff_dvd (pow_ne_zero 2 hj0) hm.ne']
        intro p
        rw [Nat.factorization_pow]
        simp only [Finsupp.smul_apply, smul_eq_mul]
        have hle := (Nat.factorization_le_iff_dvd hj0 hr0).mpr hdvd p
        rw [hr_fact p] at hle
        omega
      refine ⟨⟨Nat.pos_of_ne_zero hj0, ?_⟩, hj2⟩
      exact Nat.le_sqrt.mpr (by simpa [sq] using (Nat.le_of_dvd hm hj2).trans hmX)
  rw [hset]
  have hconv : ∑ j ∈ r.divisors, μ j = (μ * (ζ : ArithmeticFunction ℤ)) r := by
    rw [ArithmeticFunction.coe_mul_zeta_apply]
  rw [hconv, ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
  have hr1 : r = 1 ↔ Squarefree m := by
    rw [Nat.squarefree_iff_factorization_le_one hm.ne']
    constructor
    · intro h p
      have : r.factorization p = 0 := by rw [h]; simp
      rw [hr_fact p] at this
      omega
    · intro h
      refine Nat.eq_of_factorization_eq hr0 one_ne_zero fun p => ?_
      rw [hr_fact p, Nat.factorization_one, Finsupp.zero_apply]
      have := h p
      omega
  by_cases h : Squarefree m
  · rw [if_pos (hr1.mpr h), if_pos h]
  · rw [if_neg (fun h1 => h (hr1.mp h1)), if_neg h]

lemma card_multiples_Icc (X a : ℕ) (ha : 0 < a) :
    ((Finset.Icc 1 X).filter (fun m => a ∣ m)).card = X / a := by
  have hbij : (Finset.Icc 1 (X / a)).image (fun k => a * k) =
      (Finset.Icc 1 X).filter (fun m => a ∣ m) := by
    ext m
    simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_filter]
    constructor
    · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
      have hle : a * k ≤ X := by
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le ha).mp hk2
      exact ⟨⟨Nat.mul_pos ha hk1, hle⟩, dvd_mul_right a k⟩
    · rintro ⟨⟨hm1, hmX⟩, ⟨k, rfl⟩⟩
      have hk1 : 1 ≤ k := by
        rcases eq_or_ne k 0 with rfl | hk0
        · simp at hm1
        · exact Nat.pos_of_ne_zero hk0
      exact ⟨k, ⟨hk1, (Nat.le_div_iff_mul_le ha).mpr (by rw [mul_comm]; exact hmX)⟩, rfl⟩
  rw [← hbij, Finset.card_image_of_injective _ (mul_right_injective₀ ha.ne'), Nat.card_Icc]
  simp

lemma sqfreeCount_eq_sum_moebius (X : ℕ) :
    (sqfreeCount X : ℝ) = ∑ j ∈ Finset.Icc 1 (Nat.sqrt X), (μ j : ℝ) * ((X / j ^ 2 : ℕ) : ℝ) := by
  have hz : (sqfreeCount X : ℤ) =
      ∑ j ∈ Finset.Icc 1 (Nat.sqrt X), μ j * ((X / j ^ 2 : ℕ) : ℤ) := by
    calc (sqfreeCount X : ℤ)
        = ∑ m ∈ Finset.Icc 1 X, (if Squarefree m then (1 : ℤ) else 0) := by
          simp [sqfreeCount, Finset.sum_boole]
      _ = ∑ m ∈ Finset.Icc 1 X, ∑ j ∈ (Finset.Icc 1 (Nat.sqrt X)).filter (fun j => j ^ 2 ∣ m), μ j := by
          refine Finset.sum_congr rfl fun m hm => ?_
          exact (sum_sq_dvd_moebius (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2).symm
      _ = ∑ m ∈ Finset.Icc 1 X, ∑ j ∈ Finset.Icc 1 (Nat.sqrt X), if j ^ 2 ∣ m then μ j else 0 := by
          refine Finset.sum_congr rfl fun m _ => Finset.sum_filter _ _
      _ = ∑ j ∈ Finset.Icc 1 (Nat.sqrt X), ∑ m ∈ Finset.Icc 1 X, if j ^ 2 ∣ m then μ j else 0 :=
          Finset.sum_comm
      _ = ∑ j ∈ Finset.Icc 1 (Nat.sqrt X), μ j * ((X / j ^ 2 : ℕ) : ℤ) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
            card_multiples_Icc X (j ^ 2) (pow_pos (Finset.mem_Icc.mp hj).1 2), mul_comm]
  have hcast := congr_arg (Int.cast (R := ℝ)) hz
  simp only [Int.cast_natCast, Int.cast_sum, Int.cast_mul] at hcast
  exact hcast

lemma hasSum_moebius_div_sq :
    HasSum (fun j : ℕ => (μ j : ℝ) / (j : ℝ) ^ 2) (6 / Real.pi ^ 2) := by
  have h2 : (1 : ℝ) < (2 : ℂ).re := by norm_num
  have hmul := LSeries_one_mul_Lseries_moebius h2
  rw [LSeries_one_eq_riemannZeta h2, riemannZeta_two] at hmul
  have hpi : ((Real.pi : ℂ) ^ 2 / 6) ≠ 0 := by
    apply div_ne_zero
    · exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    · norm_num
  have hLval : LSeries (fun n => (μ n : ℂ)) 2 = ((6 / Real.pi ^ 2 : ℝ) : ℂ) := by
    have h1 : LSeries (fun n => (μ n : ℂ)) 2 = ((Real.pi : ℂ) ^ 2 / 6)⁻¹ :=
      eq_inv_of_mul_eq_one_right hmul
    rw [h1]
    push_cast
    field_simp
  have hsum : LSeriesSummable (fun n => (μ n : ℂ)) 2 :=
    ArithmeticFunction.LSeriesSummable_moebius_iff.mpr h2
  have hhasC : HasSum (LSeries.term (fun n => (μ n : ℂ)) 2) ((6 / Real.pi ^ 2 : ℝ) : ℂ) := by
    rw [← hLval]
    exact hsum.LSeriesHasSum
  have hhasR := Complex.reCLM.hasSum hhasC
  simp only [Complex.reCLM_apply, Complex.ofReal_re] at hhasR
  refine hhasR.congr_fun fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term]
  · rw [LSeries.term_of_ne_zero hn]
    have : ((μ n : ℂ) / (n : ℂ) ^ (2 : ℂ)) = (((μ n : ℝ) / (n : ℝ) ^ 2 : ℝ) : ℂ) := by
      rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
      push_cast
      rfl
    rw [this, Complex.ofReal_re]

lemma tendsto_sqfreeCount_div :
    Tendsto (fun X : ℕ => (sqfreeCount X : ℝ) / X) atTop (𝓝 (6 / Real.pi ^ 2)) := by
  have hsum_tend : Tendsto (fun N : ℕ => ∑ j ∈ Finset.Icc 1 N, (μ j : ℝ) / (j : ℝ) ^ 2)
      atTop (𝓝 (6 / Real.pi ^ 2)) := by
    have h1 := hasSum_moebius_div_sq.tendsto_sum_nat
    have h2 : Tendsto (fun N : ℕ => ∑ j ∈ Finset.range (N + 1), (μ j : ℝ) / (j : ℝ) ^ 2)
        atTop (𝓝 (6 / Real.pi ^ 2)) := h1.comp (tendsto_add_atTop_nat 1)
    refine h2.congr fun N => ?_
    rw [Finset.sum_range_succ', sum_Icc_one_eq_sum_range]
    simp
  have hsqrt_tend : Tendsto Nat.sqrt atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨b ^ 2, fun n hn => ?_⟩
    exact Nat.le_sqrt.mpr (by simpa [sq] using hn)
  have hmain : Tendsto (fun X : ℕ => ∑ j ∈ Finset.Icc 1 (Nat.sqrt X), (μ j : ℝ) / (j : ℝ) ^ 2)
      atTop (𝓝 (6 / Real.pi ^ 2)) := hsum_tend.comp hsqrt_tend
  have herr_bound : ∀ X : ℕ, 0 < X →
      |(sqfreeCount X : ℝ) / X - ∑ j ∈ Finset.Icc 1 (Nat.sqrt X), (μ j : ℝ) / (j : ℝ) ^ 2| ≤
        (Nat.sqrt X : ℝ) / X := by
    intro X hX
    have hXpos : (0 : ℝ) < X := Nat.cast_pos.mpr hX
    rw [sqfreeCount_eq_sum_moebius, Finset.sum_div, ← Finset.sum_sub_distrib]
    calc |∑ j ∈ Finset.Icc 1 (Nat.sqrt X), ((μ j : ℝ) * ((X / j ^ 2 : ℕ) : ℝ) / X - (μ j : ℝ) / (j : ℝ) ^ 2)|
        ≤ ∑ j ∈ Finset.Icc 1 (Nat.sqrt X), |(μ j : ℝ) * ((X / j ^ 2 : ℕ) : ℝ) / X - (μ j : ℝ) / (j : ℝ) ^ 2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.Icc 1 (Nat.sqrt X), (1 : ℝ) / X := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          have hj2 : (0 : ℝ) < (j : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr hj1) 2
          have hrew : (μ j : ℝ) * ((X / j ^ 2 : ℕ) : ℝ) / X - (μ j : ℝ) / (j : ℝ) ^ 2 =
              (μ j : ℝ) * (((X / j ^ 2 : ℕ) : ℝ) - (X : ℝ) / (j : ℝ) ^ 2) / X := by
            field_simp
          rw [hrew, abs_div, abs_mul, abs_of_pos hXpos]
          have hmu : |(μ j : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := j)
          have hfloor : |((X / j ^ 2 : ℕ) : ℝ) - (X : ℝ) / (j : ℝ) ^ 2| ≤ 1 := by
            have hle : ((X / j ^ 2 : ℕ) : ℝ) ≤ (X : ℝ) / (j : ℝ) ^ 2 := by
              rw [le_div_iff₀ hj2]
              exact_mod_cast Nat.div_mul_le_self X (j ^ 2)
            have hlt : (X : ℝ) / (j : ℝ) ^ 2 < ((X / j ^ 2 : ℕ) : ℝ) + 1 := by
              rw [div_lt_iff₀ hj2]
              have hlt' : X < (X / j ^ 2 + 1) * j ^ 2 := by
                have := Nat.lt_div_mul_add (a := X) (b := j ^ 2) (pow_pos hj1 2)
                nlinarith
              exact_mod_cast hlt'
            rw [abs_le]
            constructor <;> linarith
          have hprod : |(μ j : ℝ)| * |((X / j ^ 2 : ℕ) : ℝ) - (X : ℝ) / (j : ℝ) ^ 2| ≤ 1 := by
            nlinarith [abs_nonneg (μ j : ℝ), abs_nonneg (((X / j ^ 2 : ℕ) : ℝ) - (X : ℝ) / (j : ℝ) ^ 2)]
          exact div_le_div_of_nonneg_right hprod hXpos.le
      _ = (Nat.sqrt X : ℝ) / X := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          have : Nat.sqrt X + 1 - 1 = Nat.sqrt X := by omega
          rw [this, mul_one_div]
  have herr_tend : Tendsto (fun X : ℕ => (Nat.sqrt X : ℝ) / X) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun X : ℕ => (1 : ℝ) / Real.sqrt X) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with X hX
      have hXpos : (0 : ℝ) < X := Nat.cast_pos.mpr hX
      have hspos : 0 < Real.sqrt X := Real.sqrt_pos.mpr hXpos
      rw [Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) hXpos.le)]
      have hle : (Nat.sqrt X : ℝ) ≤ Real.sqrt X := by
        rw [Real.le_sqrt (Nat.cast_nonneg _) hXpos.le]
        have hsq : Nat.sqrt X ^ 2 ≤ X := by simpa [sq] using Nat.sqrt_le X
        exact_mod_cast hsq
      calc (Nat.sqrt X : ℝ) / X ≤ Real.sqrt X / X := div_le_div_of_nonneg_right hle hXpos.le
        _ = 1 / Real.sqrt X := by
            rw [div_eq_div_iff hXpos.ne' hspos.ne', one_mul, Real.mul_self_sqrt hXpos.le]
    · exact tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  rw [Metric.tendsto_atTop] at hmain herr_tend ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hmain (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := herr_tend (ε / 2) (half_pos hε)
  refine ⟨max 1 (max N₁ N₂), fun X hX => ?_⟩
  have h1 : 1 ≤ X := le_trans (le_max_left _ _) hX
  have h2 : N₁ ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have h3 : N₂ ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX
  have hd1 := herr_bound X h1
  have hd2 := hN₁ X h2
  have hd3 := hN₂ X h3
  rw [Real.dist_eq] at hd2 hd3 ⊢
  rw [sub_zero, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))] at hd3
  have htri := abs_sub_le ((sqfreeCount X : ℝ) / X)
    (∑ j ∈ Finset.Icc 1 (Nat.sqrt X), (μ j : ℝ) / (j : ℝ) ^ 2) (6 / Real.pi ^ 2)
  linarith

lemma summable_inv_cube : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ 3) := by
  have h := Real.summable_nat_pow_inv.mpr (show 1 < 3 by decide)
  have h' := (summable_nat_add_iff 1).mpr h
  simpa only [one_div] using h'

lemma tendsto_sum_zeta3 :
    Tendsto (fun D : ℕ => ∑ d ∈ Finset.Icc 1 D, (1 : ℝ) / (d : ℝ) ^ 3) atTop (𝓝 zeta3) := by
  have h := summable_inv_cube.hasSum.tendsto_sum_nat
  refine h.congr fun D => ?_
  exact (sum_Icc_one_eq_sum_range (fun d => (1 : ℝ) / (d : ℝ) ^ 3) D).symm

lemma tendsto_cube_weighted_sum {a : ℕ → ℝ} {C L : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ X : ℕ, |a X| ≤ C * X)
    (hlim : Tendsto (fun X : ℕ => a X / X) atTop (𝓝 L)) :
    Tendsto (fun N : ℕ => (∑ d ∈ Finset.Icc 1 N, a (N / d ^ 3)) / N) atTop (𝓝 (L * zeta3)) := by
  have hz_tail : Tendsto (fun D : ℕ => zeta3 - ∑ d ∈ Finset.Icc 1 D, (1 : ℝ) / (d : ℝ) ^ 3)
      atTop (𝓝 0) := by
    have h := tendsto_const_nhds (x := zeta3).sub tendsto_sum_zeta3
    simpa using h
  have hz_tail_bound : ∀ D N : ℕ, D ≤ N →
      ∑ d ∈ Finset.Ioc D N, (1 : ℝ) / (d : ℝ) ^ 3 ≤
        zeta3 - ∑ d ∈ Finset.Icc 1 D, (1 : ℝ) / (d : ℝ) ^ 3 := by
    intro D N hDN
    have hsplit : ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) ^ 3 =
        ∑ d ∈ Finset.Icc 1 D, (1 : ℝ) / (d : ℝ) ^ 3 +
        ∑ d ∈ Finset.Ioc D N, (1 : ℝ) / (d : ℝ) ^ 3 := by
      have hunion : Finset.Icc 1 N = Finset.Icc 1 D ∪ Finset.Ioc D N := by
        ext d; simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 D) (Finset.Ioc D N) := by
        rw [Finset.disjoint_left]; intro d h1 h2
        simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
      rw [hunion, Finset.sum_union hdisj]
    have hle : ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (d : ℝ) ^ 3 ≤ zeta3 := by
      rw [sum_Icc_one_eq_sum_range]
      exact summable_inv_cube.sum_le_tsum (Finset.range N) (fun n _ => by positivity)
    linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hMpos : 0 < C + |L| + 1 := by linarith [abs_nonneg L]
  have htail_ev := (Metric.tendsto_atTop.mp hz_tail) (ε / (3 * (C + |L| + 1))) (by positivity)
  obtain ⟨D, hD⟩ := htail_ev
  have hDtail : |zeta3 - ∑ d ∈ Finset.Icc 1 D, (1 : ℝ) / (d : ℝ) ^ 3| < ε / (3 * (C + |L| + 1)) := by
    have := hD D le_rfl
    rwa [Real.dist_eq, sub_zero] at this
  have hDtail_nonneg : 0 ≤ zeta3 - ∑ d ∈ Finset.Icc 1 D, (1 : ℝ) / (d : ℝ) ^ 3 := by
    have hle := hz_tail_bound D D le_rfl
    simp only [Finset.Ioc_eq_empty_of_le le_rfl, Finset.sum_empty] at hle
    exact hle
  rw [abs_of_nonneg hDtail_nonneg] at hDtail
  have hhead_tend : Tendsto
      (fun N : ℕ => ∑ d ∈ Finset.Icc 1 D, a (N / d ^ 3) / N) atTop
      (𝓝 (∑ d ∈ Finset.Icc 1 D, L * ((1 : ℝ) / (d : ℝ) ^ 3))) := by
    refine tendsto_finsetSum _ fun d hd => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hd3pos : 0 < d ^ 3 := pow_pos hd1 3
    have hdiv_atTop : Tendsto (fun N : ℕ => N / d ^ 3) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      exact ⟨b * d ^ 3, fun N hN => (Nat.le_div_iff_mul_le hd3pos).mpr hN⟩
    have hratio : Tendsto (fun N : ℕ => ((N / d ^ 3 : ℕ) : ℝ) / N) atTop (𝓝 (1 / (d : ℝ) ^ 3)) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      refine ⟨max 1 (Nat.ceil (1 / δ) + 1), fun N hN => ?_⟩
      have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
      have hd3r : (0 : ℝ) < (d : ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr hd1) 3
      rw [Real.dist_eq]
      have hle : ((N / d ^ 3 : ℕ) : ℝ) / N ≤ 1 / (d : ℝ) ^ 3 := by
        rw [div_le_div_iff₀ hNpos hd3r, one_mul]
        exact_mod_cast Nat.div_mul_le_self N (d ^ 3)
      have hgt : 1 / (d : ℝ) ^ 3 - 1 / N < ((N / d ^ 3 : ℕ) : ℝ) / N := by
        have hlt' : N < (N / d ^ 3 + 1) * d ^ 3 := by
          have := Nat.lt_div_mul_add (a := N) (b := d ^ 3) hd3pos
          nlinarith
        have hltR : (N : ℝ) < (((N / d ^ 3 : ℕ) : ℝ) + 1) * (d : ℝ) ^ 3 := by exact_mod_cast hlt'
        have h1 : (N : ℝ) / (d : ℝ) ^ 3 - 1 < ((N / d ^ 3 : ℕ) : ℝ) := by
          rw [sub_lt_iff_lt_add, div_lt_iff₀ hd3r]
          exact hltR
        have h2 := div_lt_div_of_pos_right h1 hNpos
        have h3 : ((N : ℝ) / (d : ℝ) ^ 3 - 1) / N = 1 / (d : ℝ) ^ 3 - 1 / N := by field_simp
        linarith
      have h1N : 1 / (N : ℝ) < δ := by
        have hceil : (1 / δ : ℝ) < N := by
          have h2 : Nat.ceil (1 / δ) + 1 ≤ N := le_trans (le_max_right _ _) hN
          have h3 : (1 / δ : ℝ) ≤ (Nat.ceil (1 / δ) : ℝ) := Nat.le_ceil _
          have h4 : (Nat.ceil (1 / δ) : ℝ) + 1 ≤ N := by exact_mod_cast h2
          linarith
        rw [div_lt_iff₀ hNpos]
        have := (div_lt_iff₀ hδ).mp hceil
        linarith
      rw [abs_lt]
      constructor <;> linarith
    have hprod := (hlim.comp hdiv_atTop).mul hratio
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop (d ^ 3)] with N hN
    have hq0 : ((N / d ^ 3 : ℕ) : ℝ) ≠ 0 := by
      have : 1 ≤ N / d ^ 3 := (Nat.le_div_iff_mul_le hd3pos).mpr (by simpa using hN)
      exact Nat.cast_ne_zero.mpr (by omega)
    dsimp only [Function.comp_apply]
    field_simp
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hhead_tend) (ε / 3) (by positivity)
  refine ⟨max 1 (max D N₀), fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hND : D ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNN0 : N₀ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hsplit : (∑ d ∈ Finset.Icc 1 N, a (N / d ^ 3)) / N =
      (∑ d ∈ Finset.Icc 1 D, a (N / d ^ 3) / N) +
      (∑ d ∈ Finset.Ioc D N, a (N / d ^ 3) / N) := by
    rw [Finset.sum_div]
    have hunion : Finset.Icc 1 N = Finset.Icc 1 D ∪ Finset.Ioc D N := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 D) (Finset.Ioc D N) := by
      rw [Finset.disjoint_left]; intro d h1 h2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
    rw [hunion, Finset.sum_union hdisj]
  have hhead_err : |∑ d ∈ Finset.Icc 1 D, a (N / d ^ 3) / N -
      L * ∑ d ∈ Finset.Icc 1 D, (1 : ℝ) / (d : ℝ) ^ 3| < ε / 3 := by
    have := hN₀ N hNN0
    rw [Real.dist_eq, ← Finset.mul_sum] at this
    exact this
  have htail_err : |∑ d ∈ Finset.Ioc D N, a (N / d ^ 3) / N| ≤
      C * (zeta3 - ∑ d ∈ Finset.Icc 1 D, (1 : ℝ) / (d : ℝ) ^ 3) := by
    calc |∑ d ∈ Finset.Ioc D N, a (N / d ^ 3) / N|
        ≤ ∑ d ∈ Finset.Ioc D N, |a (N / d ^ 3) / N| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Finset.Ioc D N, C * ((1 : ℝ) / (d : ℝ) ^ 3) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hd1 : 1 ≤ d := by have := (Finset.mem_Ioc.mp hd).1; omega
          have hd3pos : (0 : ℝ) < (d : ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr hd1) 3
          rw [abs_div, abs_of_pos hNpos]
          calc |a (N / d ^ 3)| / N ≤ (C * ((N / d ^ 3 : ℕ) : ℝ)) / N :=
                div_le_div_of_nonneg_right (hbound _) hNpos.le
            _ = C * (((N / d ^ 3 : ℕ) : ℝ) / N) := by ring
            _ ≤ C * ((1 : ℝ) / (d : ℝ) ^ 3) := by
                refine mul_le_mul_of_nonneg_left ?_ hC
                rw [div_le_div_iff₀ hNpos hd3pos, one_mul]
                exact_mod_cast Nat.div_mul_le_self N (d ^ 3)
      _ = C * ∑ d ∈ Finset.Ioc D N, (1 : ℝ) / (d : ℝ) ^ 3 := by rw [← Finset.mul_sum]
      _ ≤ C * (zeta3 - ∑ d ∈ Finset.Icc 1 D, (1 : ℝ) / (d : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left (hz_tail_bound D N hND) hC
  have htail_lt : C * (zeta3 - ∑ d ∈ Finset.Icc 1 D, (1 : ℝ) / (d : ℝ) ^ 3) < ε / 3 := by
    have h1 : C < C + |L| + 1 := by linarith [abs_nonneg L]
    calc C * (zeta3 - ∑ d ∈ Finset.Icc 1 D, (1 : ℝ) / (d : ℝ) ^ 3)
        ≤ (C + |L| + 1) * (zeta3 - ∑ d ∈ Finset.Icc 1 D, (1 : ℝ) / (d : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_right h1.le hDtail_nonneg
      _ < (C + |L| + 1) * (ε / (3 * (C + |L| + 1))) :=
          mul_lt_mul_of_pos_left hDtail hMpos
      _ = ε / 3 := by field_simp
  have hL_lt : |L * ∑ d ∈ Finset.Icc 1 D, (1 : ℝ) / (d : ℝ) ^ 3 - L * zeta3| < ε / 3 := by
    rw [← mul_sub, abs_mul, abs_sub_comm, abs_of_nonneg hDtail_nonneg]
    have h1 : |L| < C + |L| + 1 := by linarith
    calc |L| * (zeta3 - ∑ d ∈ Finset.Icc 1 D, (1 : ℝ) / (d : ℝ) ^ 3)
        ≤ (C + |L| + 1) * (zeta3 - ∑ d ∈ Finset.Icc 1 D, (1 : ℝ) / (d : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_right h1.le hDtail_nonneg
      _ < (C + |L| + 1) * (ε / (3 * (C + |L| + 1))) :=
          mul_lt_mul_of_pos_left hDtail hMpos
      _ = ε / 3 := by field_simp
  rw [Real.dist_eq, hsplit]
  have hcalc : (∑ d ∈ Finset.Icc 1 D, a (N / d ^ 3) / N) +
      (∑ d ∈ Finset.Ioc D N, a (N / d ^ 3) / N) - L * zeta3 =
      ((∑ d ∈ Finset.Icc 1 D, a (N / d ^ 3) / N) - L * ∑ d ∈ Finset.Icc 1 D, (1 : ℝ) / (d : ℝ) ^ 3) +
      (L * ∑ d ∈ Finset.Icc 1 D, (1 : ℝ) / (d : ℝ) ^ 3 - L * zeta3) +
      (∑ d ∈ Finset.Ioc D N, a (N / d ^ 3) / N) := by ring
  rw [hcalc]
  have htri1 := abs_add_le
    (((∑ d ∈ Finset.Icc 1 D, a (N / d ^ 3) / N) - L * ∑ d ∈ Finset.Icc 1 D, (1 : ℝ) / (d : ℝ) ^ 3) +
     (L * ∑ d ∈ Finset.Icc 1 D, (1 : ℝ) / (d : ℝ) ^ 3 - L * zeta3))
    (∑ d ∈ Finset.Ioc D N, a (N / d ^ 3) / N)
  have htri2 := abs_add_le
    ((∑ d ∈ Finset.Icc 1 D, a (N / d ^ 3) / N) - L * ∑ d ∈ Finset.Icc 1 D, (1 : ℝ) / (d : ℝ) ^ 3)
    (L * ∑ d ∈ Finset.Icc 1 D, (1 : ℝ) / (d : ℝ) ^ 3 - L * zeta3)
  linarith

lemma tendsto_c1_add_c2_div :
    Tendsto (fun N : ℕ => ((c1 N : ℝ) + (c2 N : ℝ)) / N) atTop (𝓝 (6 * zeta3 / Real.pi ^ 2)) := by
  have hbound : ∀ X : ℕ, |(sqfreeCount X : ℝ)| ≤ 1 * X := by
    intro X
    rw [abs_of_nonneg (Nat.cast_nonneg _), one_mul]
    have hcard : sqfreeCount X ≤ X := by
      calc sqfreeCount X ≤ (Finset.Icc 1 X).card := Finset.card_filter_le _ _
        _ = X := by rw [Nat.card_Icc]; omega
    exact_mod_cast hcard
  have h := tendsto_cube_weighted_sum zero_le_one hbound tendsto_sqfreeCount_div
  have heq : 6 / Real.pi ^ 2 * zeta3 = 6 * zeta3 / Real.pi ^ 2 := by ring
  rw [heq] at h
  refine h.congr fun N => ?_
  have hnat := c1_add_c2 N
  have hreal : (c1 N : ℝ) + (c2 N : ℝ) = ∑ d ∈ Finset.Icc 1 N, (sqfreeCount (N / d ^ 3) : ℝ) := by
    exact_mod_cast hnat
  rw [hreal]

/-! ### Section 3: Rectangle Newman Tauberian Theorem and M(N) / N -> 0 -/

noncomputable def rectInt (F : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  (∫ x : ℝ in a..b, F (x + c * I)) - (∫ x : ℝ in a..b, F (x + d * I)) +
    I * (∫ y : ℝ in c..d, F (b + y * I)) - I * (∫ y : ℝ in c..d, F (a + y * I))

lemma rectInt_eq_zero_of_differentiableOn {F : ℂ → ℂ} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (hF : DifferentiableOn ℂ F (Set.Icc a b ×ℂ Set.Icc c d)) :
    rectInt F a b c d = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F (a + c * I) (b + d * I)
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im,
    zero_add, Set.uIcc_of_le hab, Set.uIcc_of_le hcd, smul_eq_mul] at h
  exact h hF

lemma hasDerivAt_ofReal_comp_real {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t : ℝ => (f t : ℂ)) (f' : ℂ) x := by
  simpa using! Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hf

lemma integral_inv_add_mul_I_horiz {y a b : ℝ} (hy : y ≠ 0) :
    ∫ x : ℝ in a..b, ((x : ℂ) + (y : ℂ) * I)⁻¹ =
      (((1 / 2 * Real.log (b ^ 2 + y ^ 2) : ℝ) : ℂ) - I * (Real.arctan (b / y) : ℂ)) -
      (((1 / 2 * Real.log (a ^ 2 + y ^ 2) : ℝ) : ℂ) - I * (Real.arctan (a / y) : ℂ)) := by
  have hpos : ∀ x : ℝ, 0 < x ^ 2 + y ^ 2 := fun x => by positivity
  have hne : ∀ x : ℝ, (x : ℂ) + (y : ℂ) * I ≠ 0 := by
    intro x h
    have := congr_arg Complex.im h
    simp at this
    exact hy this
  have hderiv : ∀ x : ℝ, HasDerivAt
      (fun t : ℝ => (((1 / 2 * Real.log (t ^ 2 + y ^ 2) : ℝ) : ℂ) - I * (Real.arctan (t / y) : ℂ)))
      (((x : ℂ) + (y : ℂ) * I)⁻¹) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => 1 / 2 * Real.log (t ^ 2 + y ^ 2)) (x / (x ^ 2 + y ^ 2)) x := by
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2 + y ^ 2) (2 * x) x := by
        simpa using ((hasDerivAt_pow 2 x).add_const (y ^ 2))
      have hlog := (hsq.log (hpos x).ne').const_mul (1 / 2 : ℝ)
      have heq : 1 / 2 * (2 * x / (x ^ 2 + y ^ 2)) = x / (x ^ 2 + y ^ 2) := by ring
      rwa [heq] at hlog
    have h2 : HasDerivAt (fun t : ℝ => Real.arctan (t / y)) (y / (x ^ 2 + y ^ 2)) x := by
      have hdiv : HasDerivAt (fun t : ℝ => t / y) (1 / y) x := by
        simpa using (hasDerivAt_id x).div_const y
      have harc := (Real.hasDerivAt_arctan (x / y)).comp x hdiv
      have heq : 1 / (1 + (x / y) ^ 2) * (1 / y) = y / (x ^ 2 + y ^ 2) := by
        have hpos' : x ^ 2 + y ^ 2 ≠ 0 := (hpos x).ne'
        field_simp
        ring
      rwa [heq] at harc
    have hcomb := (hasDerivAt_ofReal_comp_real h1).sub
      ((hasDerivAt_ofReal_comp_real h2).const_mul I)
    have heq : ((x / (x ^ 2 + y ^ 2) : ℝ) : ℂ) - I * ((y / (x ^ 2 + y ^ 2) : ℝ) : ℂ) =
        ((x : ℂ) + (y : ℂ) * I)⁻¹ := by
      apply eq_inv_of_mul_eq_one_right
      have hposC : ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) ≠ 0 := by exact_mod_cast (hpos x).ne'
      push_cast
      field_simp [hposC]
      ring_nf
      rw [Complex.I_sq]
      ring
    rwa [heq] at hcomb
  have hcont : Continuous (fun x : ℝ => ((x : ℂ) + (y : ℂ) * I)⁻¹) :=
    (Complex.continuous_ofReal.add continuous_const).inv₀ hne
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
    (hcont.intervalIntegrable a b)

lemma integral_inv_add_mul_I_vert {x c d : ℝ} (hx : x ≠ 0) :
    I * ∫ y : ℝ in c..d, ((x : ℂ) + (y : ℂ) * I)⁻¹ =
      (((1 / 2 * Real.log (x ^ 2 + d ^ 2) : ℝ) : ℂ) + I * (Real.arctan (d / x) : ℂ)) -
      (((1 / 2 * Real.log (x ^ 2 + c ^ 2) : ℝ) : ℂ) + I * (Real.arctan (c / x) : ℂ)) := by
  have hpos : ∀ y : ℝ, 0 < x ^ 2 + y ^ 2 := fun y => by positivity
  have hne : ∀ y : ℝ, (x : ℂ) + (y : ℂ) * I ≠ 0 := by
    intro y h
    have := congr_arg Complex.re h
    simp at this
    exact hx this
  have hderiv : ∀ y : ℝ, HasDerivAt
      (fun t : ℝ => (((1 / 2 * Real.log (x ^ 2 + t ^ 2) : ℝ) : ℂ) + I * (Real.arctan (t / x) : ℂ)))
      (I * ((x : ℂ) + (y : ℂ) * I)⁻¹) y := by
    intro y
    have h1 : HasDerivAt (fun t : ℝ => 1 / 2 * Real.log (x ^ 2 + t ^ 2)) (y / (x ^ 2 + y ^ 2)) y := by
      have hsq : HasDerivAt (fun t : ℝ => x ^ 2 + t ^ 2) (2 * y) y := by
        simpa using ((hasDerivAt_pow 2 y).const_add (x ^ 2))
      have hlog := (hsq.log (hpos y).ne').const_mul (1 / 2 : ℝ)
      have heq : 1 / 2 * (2 * y / (x ^ 2 + y ^ 2)) = y / (x ^ 2 + y ^ 2) := by ring
      rwa [heq] at hlog
    have h2 : HasDerivAt (fun t : ℝ => Real.arctan (t / x)) (x / (x ^ 2 + y ^ 2)) y := by
      have hdiv : HasDerivAt (fun t : ℝ => t / x) (1 / x) y := by
        simpa using (hasDerivAt_id y).div_const x
      have harc := (Real.hasDerivAt_arctan (y / x)).comp y hdiv
      have heq : 1 / (1 + (y / x) ^ 2) * (1 / x) = x / (x ^ 2 + y ^ 2) := by
        have hpos' : x ^ 2 + y ^ 2 ≠ 0 := (hpos y).ne'
        field_simp
      rwa [heq] at harc
    have hcomb := (hasDerivAt_ofReal_comp_real h1).add
      ((hasDerivAt_ofReal_comp_real h2).const_mul I)
    have heq : ((y / (x ^ 2 + y ^ 2) : ℝ) : ℂ) + I * ((x / (x ^ 2 + y ^ 2) : ℝ) : ℂ) =
        I * ((x : ℂ) + (y : ℂ) * I)⁻¹ := by
      have hposC : ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) ≠ 0 := by exact_mod_cast (hpos y).ne'
      have hne' := hne y
      push_cast
      field_simp [hposC, hne']
      ring_nf
      rw [Complex.I_sq]
      ring
    rwa [heq] at hcomb
  have hcont : Continuous (fun y : ℝ => I * ((x : ℂ) + (y : ℂ) * I)⁻¹) :=
    continuous_const.mul ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).inv₀ hne)
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hderiv y)
    (hcont.intervalIntegrable c d)

lemma rectInt_inv_eq {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) :
    rectInt (fun z => z⁻¹) (-δ) R (-R) R = 2 * Real.pi * I := by
  dsimp only [rectInt]
  rw [integral_inv_add_mul_I_horiz (neg_ne_zero.mpr hR.ne'),
    integral_inv_add_mul_I_horiz hR.ne',
    integral_inv_add_mul_I_vert hR.ne',
    integral_inv_add_mul_I_vert (neg_ne_zero.mpr hδ.ne')]
  have hdiv1 : R / (-R) = -1 := by rw [div_neg, div_self hR.ne']
  have hdiv2 : (-δ) / (-R) = δ / R := neg_div_neg_eq δ R
  have hdiv3 : R / R = 1 := div_self hR.ne'
  have hdiv4 : (-δ) / R = -(δ / R) := neg_div R δ
  have hdiv5 : (-R) / R = -1 := by rw [neg_div, div_self hR.ne']
  have hdiv6 : R / (-δ) = -(R / δ) := by rw [div_neg]
  have hdiv7 : (-R) / (-δ) = R / δ := neg_div_neg_eq R δ
  have hinv : Real.arctan (R / δ) = Real.pi / 2 - Real.arctan (δ / R) := by
    have : R / δ = (δ / R)⁻¹ := by rw [inv_div]
    rw [this]
    exact Real.arctan_inv_of_pos (div_pos hδ hR)
  simp only [neg_sq, hdiv1, hdiv2, hdiv3, hdiv4, hdiv5, hdiv6, hdiv7,
    Real.arctan_neg, Real.arctan_one, hinv]
  push_cast
  ring

lemma rectInt_div_id_eq {H : ℂ → ℂ} {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R)
    (hH : DifferentiableOn ℂ H (Set.Icc (-δ) R ×ℂ Set.Icc (-R) R)) :
    rectInt (fun z => H z / z) (-δ) R (-R) R = 2 * Real.pi * I * H 0 := by
  have hnhds : Set.Icc (-δ) R ×ℂ Set.Icc (-R) R ∈ 𝓝 (0 : ℂ) := by
    refine Filter.mem_of_superset
      (((isOpen_Ioo (a := -δ) (b := R)).reProdIm (isOpen_Ioo (a := -R) (b := R))).mem_nhds ?_) ?_
    · refine ⟨?_, ?_⟩
      · simp [Set.mem_Ioo, hδ, hR]
      · simp [Set.mem_Ioo, hR]
    · intro z hz
      exact ⟨Set.Ioo_subset_Icc_self hz.1, Set.Ioo_subset_Icc_self hz.2⟩
  have hdslope : DifferentiableOn ℂ (dslope H 0) (Set.Icc (-δ) R ×ℂ Set.Icc (-R) R) :=
    (Complex.differentiableOn_dslope hnhds).mpr hH
  have hzero : rectInt (dslope H 0) (-δ) R (-R) R = 0 :=
    rectInt_eq_zero_of_differentiableOn (by linarith) (by linarith) hdslope
  have hcontH : ContinuousOn H (Set.Icc (-δ) R ×ℂ Set.Icc (-R) R) := hH.continuousOn
  have hH_horiz : ∀ y : ℝ, y ∈ Set.Icc (-R) R → y ≠ 0 →
      ∫ x : ℝ in (-δ)..R, dslope H 0 (x + y * I) =
        (∫ x : ℝ in (-δ)..R, H (x + y * I) / (x + y * I)) -
        H 0 * ∫ x : ℝ in (-δ)..R, ((x : ℂ) + (y : ℂ) * I)⁻¹ := by
    intro y hy hy0
    have hne : ∀ x : ℝ, (x : ℂ) + (y : ℂ) * I ≠ 0 := by
      intro x h; have := congr_arg Complex.im h; simp at this; exact hy0 this
    have heq : ∀ x : ℝ, dslope H 0 (x + y * I) =
        H (x + y * I) / (x + y * I) - H 0 * ((x : ℂ) + (y : ℂ) * I)⁻¹ := by
      intro x
      rw [dslope_of_ne _ (hne x), slope_def_field, sub_zero, sub_div, div_eq_mul_inv (H 0)]
    simp_rw [heq]
    have hc1 : ContinuousOn (fun x : ℝ => H (x + y * I) / (x + y * I)) (Set.Icc (-δ) R) := by
      have hmap : ContinuousOn (fun x : ℝ => (x : ℂ) + (y : ℂ) * I) (Set.Icc (-δ) R) :=
        (Complex.continuous_ofReal.add continuous_const).continuousOn
      have hsub : Set.MapsTo (fun x : ℝ => (x : ℂ) + (y : ℂ) * I)
          (Set.Icc (-δ) R) (Set.Icc (-δ) R ×ℂ Set.Icc (-R) R) := by
        intro x hx; exact ⟨by simpa using hx, by simpa using hy⟩
      exact (hcontH.comp hmap hsub).div hmap (fun x _ => hne x)
    have hc2 : ContinuousOn (fun x : ℝ => H 0 * ((x : ℂ) + (y : ℂ) * I)⁻¹) (Set.Icc (-δ) R) :=
      continuousOn_const.mul ((Complex.continuous_ofReal.add continuous_const).continuousOn.inv₀
        (fun x _ => hne x))
    rw [intervalIntegral.integral_sub
        (hc1.intervalIntegrable_of_Icc (by linarith))
        (hc2.intervalIntegrable_of_Icc (by linarith)),
      intervalIntegral.integral_const_mul]
  have hH_vert : ∀ x : ℝ, x ∈ Set.Icc (-δ) R → x ≠ 0 →
      ∫ y : ℝ in (-R)..R, dslope H 0 (x + y * I) =
        (∫ y : ℝ in (-R)..R, H (x + y * I) / (x + y * I)) -
        H 0 * ∫ y : ℝ in (-R)..R, ((x : ℂ) + (y : ℂ) * I)⁻¹ := by
    intro x hx hx0
    have hne : ∀ y : ℝ, (x : ℂ) + (y : ℂ) * I ≠ 0 := by
      intro y h; have := congr_arg Complex.re h; simp at this; exact hx0 this
    have heq : ∀ y : ℝ, dslope H 0 (x + y * I) =
        H (x + y * I) / (x + y * I) - H 0 * ((x : ℂ) + (y : ℂ) * I)⁻¹ := by
      intro y
      rw [dslope_of_ne _ (hne y), slope_def_field, sub_zero, sub_div, div_eq_mul_inv (H 0)]
    simp_rw [heq]
    have hc1 : ContinuousOn (fun y : ℝ => H (x + y * I) / (x + y * I)) (Set.Icc (-R) R) := by
      have hmap : ContinuousOn (fun y : ℝ => (x : ℂ) + (y : ℂ) * I) (Set.Icc (-R) R) :=
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
      have hsub : Set.MapsTo (fun y : ℝ => (x : ℂ) + (y : ℂ) * I)
          (Set.Icc (-R) R) (Set.Icc (-δ) R ×ℂ Set.Icc (-R) R) := by
        intro y hy; exact ⟨by simpa using hx, by simpa using hy⟩
      exact (hcontH.comp hmap hsub).div hmap (fun y _ => hne y)
    have hc2 : ContinuousOn (fun y : ℝ => H 0 * ((x : ℂ) + (y : ℂ) * I)⁻¹) (Set.Icc (-R) R) :=
      continuousOn_const.mul
        ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn.inv₀
          (fun y _ => hne y))
    rw [intervalIntegral.integral_sub
        (hc1.intervalIntegrable_of_Icc (by linarith))
        (hc2.intervalIntegrable_of_Icc (by linarith)),
      intervalIntegral.integral_const_mul]
  dsimp only [rectInt] at hzero
  rw [hH_horiz (-R) ⟨le_rfl, by linarith⟩ (neg_ne_zero.mpr hR.ne'),
    hH_horiz R ⟨by linarith, le_rfl⟩ hR.ne',
    hH_vert R ⟨by linarith, le_rfl⟩ hR.ne',
    hH_vert (-δ) ⟨le_rfl, by linarith⟩ (neg_ne_zero.mpr hδ.ne')] at hzero
  have hlin : rectInt (fun z => H z / z) (-δ) R (-R) R -
      H 0 * rectInt (fun z => z⁻¹) (-δ) R (-R) R = 0 := by
    dsimp only [rectInt]
    linear_combination hzero
  rw [rectInt_inv_eq hδ hR] at hlin
  linear_combination hlin

/-! ### Section 3B: Finite Laplace transform gT and Newman's Tauberian theorem -/

noncomputable def gT (f : ℝ → ℂ) (T : ℝ) (z : ℂ) : ℂ :=
  ∫ t : ℝ in (0 : ℝ)..T, f t * Complex.exp (-z * t)

lemma differentiable_gT {f : ℝ → ℂ} {B T : ℝ} (hB : 0 ≤ B) (hT : 0 ≤ T)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioi 0)))
    (hf_bound : ∀ t ∈ Set.Ioi (0 : ℝ), ‖f t‖ ≤ B) :
    Differentiable ℂ (gT f T) := by
  intro z₀
  have hsub : Set.uIoc 0 T ⊆ Set.Ioi 0 := by rw [Set.uIoc_of_le hT]; exact Set.Ioc_subset_Ioi_self
  have hmeas_uIoc : AEStronglyMeasurable f (volume.restrict (Set.uIoc 0 T)) :=
    hf_meas.mono_set hsub
  let F : ℂ → ℝ → ℂ := fun z t => f t * Complex.exp (-z * t)
  let F' : ℂ → ℝ → ℂ := fun z t => f t * (-(t : ℂ) * Complex.exp (-z * t))
  let M : ℝ := B * T * Real.exp ((‖z₀‖ + 1) * T)
  have hres := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (a := (0 : ℝ)) (b := T) (F := F) (F' := F') (x₀ := z₀)
    (s := Metric.ball z₀ 1) (bound := fun _ => M)
    (Metric.ball_mem_nhds z₀ zero_lt_one)
    (Eventually.of_forall fun z =>
      hmeas_uIoc.mul ((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable))
    (by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
      refine (integrableOn_const (C := B * Real.exp (‖z₀‖ * T)) (hs := measure_Ioc_lt_top.ne)).mono'
        (hmeas_uIoc.mono_set (by rw [Set.uIoc_of_le hT]) |>.mul
          ((Complex.continuous_exp.comp
            (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [norm_mul, Complex.norm_exp]
      have hre : (-z₀ * (t : ℂ)).re ≤ ‖z₀‖ * T := by
        have : (-z₀ * (t : ℂ)).re = -z₀.re * t := by simp
        rw [this]
        have h1 : -z₀.re ≤ ‖z₀‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm z₀)
        nlinarith [ht.1, ht.2, norm_nonneg z₀]
      exact mul_le_mul (hf_bound t ht.1) (Real.exp_le_exp.mpr hre) (Real.exp_pos _).le hB)
    (hmeas_uIoc.mul (((Complex.continuous_ofReal.neg).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable))
    (Eventually.of_forall fun t ht z hz => by
      rw [Set.uIoc_of_le hT] at ht
      have hznorm : ‖z‖ ≤ ‖z₀‖ + 1 := by
        have hdist : ‖z - z₀‖ < 1 := by simpa [Complex.dist_eq] using Metric.mem_ball.mp hz
        have htri : ‖z‖ ≤ ‖z - z₀‖ + ‖z₀‖ := by
          simpa using norm_add_le (z - z₀) z₀
        linarith
      dsimp only [F', M]
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht.1.le,
        Complex.norm_exp]
      have hre : (-z * (t : ℂ)).re ≤ (‖z₀‖ + 1) * T := by
        have : (-z * (t : ℂ)).re = -z.re * t := by simp
        rw [this]
        have h1 : -z.re ≤ ‖z‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm z)
        nlinarith [ht.1, ht.2, norm_nonneg z₀]
      have hft : ‖f t‖ * t ≤ B * T :=
        mul_le_mul (hf_bound t ht.1) ht.2 ht.1.le hB
      rw [← mul_assoc]
      exact mul_le_mul hft (Real.exp_le_exp.mpr hre) (Real.exp_pos _).le (mul_nonneg hB hT))
    intervalIntegrable_const
    (Eventually.of_forall fun t _ z _ => by
      dsimp only [F, F']
      have h1 : HasDerivAt (fun w : ℂ => -w * (t : ℂ)) (-(t : ℂ)) z := by
        simpa using ((hasDerivAt_id z).neg).mul_const (t : ℂ)
      have h2 := h1.cexp.const_mul (f t)
      have heq : f t * (Complex.exp (-z * (t : ℂ)) * -(t : ℂ)) =
          f t * (-(t : ℂ) * Complex.exp (-z * (t : ℂ))) := by ring
      rwa [heq] at h2)
  exact hres.2.differentiableAt

lemma tail_bound_right {f : ℝ → ℂ} {g : ℂ → ℂ} {B T : ℝ} (_hB : 0 ≤ B) (hT : 0 ≤ T)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioi 0)))
    (hf_bound : ∀ t ∈ Set.Ioi (0 : ℝ), ‖f t‖ ≤ B)
    (hg_eq : ∀ z : ℂ, 0 < z.re → g z = ∫ t in Set.Ioi (0 : ℝ), f t * Complex.exp (-z * t))
    {z : ℂ} (hz : 0 < z.re) :
    ‖(g z - gT f T z) * Complex.exp (T * z)‖ ≤ B / z.re := by
  have hint0 : IntegrableOn (fun t : ℝ => f t * Complex.exp (-z * t)) (Set.Ioi 0) := by
    have hdom : IntegrableOn (fun t : ℝ => B * Real.exp (-z.re * t)) (Set.Ioi 0) :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz) 0).const_mul B
    refine hdom.mono' (hf_meas.mul ((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, Complex.norm_exp]
    have hre : (-z * (t : ℂ)).re = -z.re * t := by simp
    rw [hre]
    exact mul_le_mul_of_nonneg_right (hf_bound t ht) (Real.exp_pos _).le
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 T ∪ Set.Ioi T := by
    ext t; simp only [Set.mem_Ioi, Set.mem_Ioc, Set.mem_union]
    constructor
    · intro ht
      by_cases hle : t ≤ T
      · exact Or.inl ⟨ht, hle⟩
      · exact Or.inr (lt_of_not_ge hle)
    · rintro (⟨ht, _⟩ | ht)
      · exact ht
      · exact lt_of_le_of_lt hT ht
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) T) (Set.Ioi T) := by
    rw [Set.disjoint_left]; intro t h1 h2; exact not_lt_of_ge h1.2 h2
  have hsplit : g z = gT f T z + ∫ t in Set.Ioi T, f t * Complex.exp (-z * t) := by
    rw [hg_eq z hz, hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
      (hint0.mono_set (hunion ▸ Set.subset_union_left))
      (hint0.mono_set (hunion ▸ Set.subset_union_right))]
    rw [gT, intervalIntegral.integral_of_le hT]
  have hsub : g z - gT f T z = ∫ t in Set.Ioi T, f t * Complex.exp (-z * t) := by
    rw [hsplit]; ring
  have hnorm_tail : ‖g z - gT f T z‖ ≤ B * Real.exp (-z.re * T) / z.re := by
    rw [hsub]
    calc ‖∫ t in Set.Ioi T, f t * Complex.exp (-z * t)‖
        ≤ ∫ t in Set.Ioi T, ‖f t * Complex.exp (-z * t)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Set.Ioi T, B * Real.exp (-z.re * t) := by
          refine setIntegral_mono_on
            ((hint0.mono_set (hunion ▸ Set.subset_union_right)).norm)
            ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz) T).const_mul B)
            measurableSet_Ioi fun t ht => ?_
          rw [norm_mul, Complex.norm_exp]
          have hre : (-z * (t : ℂ)).re = -z.re * t := by simp
          rw [hre]
          exact mul_le_mul_of_nonneg_right (hf_bound t (lt_of_le_of_lt hT ht)) (Real.exp_pos _).le
      _ = B * ∫ t in Set.Ioi T, Real.exp (-z.re * t) := integral_const_mul _ _
      _ = B * Real.exp (-z.re * T) / z.re := by
          rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hz) T]
          field_simp
  rw [norm_mul, Complex.norm_exp]
  have hreT : ((T : ℂ) * z).re = T * z.re := by simp
  rw [hreT]
  calc ‖g z - gT f T z‖ * Real.exp (T * z.re)
      ≤ (B * Real.exp (-z.re * T) / z.re) * Real.exp (T * z.re) :=
        mul_le_mul_of_nonneg_right hnorm_tail (Real.exp_pos _).le
    _ = B / z.re := by
        rw [mul_div_right_comm, mul_assoc, ← Real.exp_add]
        have : -z.re * T + T * z.re = 0 := by ring
        rw [this, Real.exp_zero, mul_one]

lemma gT_bound_left {f : ℝ → ℂ} {B T : ℝ} (hB : 0 ≤ B) (hT : 0 ≤ T)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioi 0)))
    (hf_bound : ∀ t ∈ Set.Ioi (0 : ℝ), ‖f t‖ ≤ B)
    {z : ℂ} (hz : z.re < 0) :
    ‖gT f T z * Complex.exp (T * z)‖ ≤ B / (-z.re) := by
  have hpos : 0 < -z.re := neg_pos.mpr hz
  have hint_norm : IntervalIntegrable (fun t : ℝ => ‖f t * Complex.exp (-z * t)‖) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    have hdom : IntegrableOn (fun t : ℝ => B * Real.exp (-z.re * t)) (Set.Ioc 0 T) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul B).integrableOn_Ioc
    refine hdom.mono' ((hf_meas.mono_set Set.Ioc_subset_Ioi_self).mul
      ((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable)).norm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, Complex.norm_exp]
    have hre : (-z * (t : ℂ)).re = -z.re * t := by simp
    rw [hre]
    exact mul_le_mul_of_nonneg_right (hf_bound t ht.1) (Real.exp_pos _).le
  have hint_exp : ∫ t : ℝ in (0 : ℝ)..T, Real.exp (-z.re * t) = (Real.exp (-z.re * T) - 1) / (-z.re) := by
    have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => Real.exp (-z.re * s) / (-z.re))
        (Real.exp (-z.re * t)) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ => -z.re * s) (-z.re) t := by
        simpa using (hasDerivAt_id t).const_mul (-z.re)
      have h2 := (h1.exp).div_const (-z.re)
      have heq : Real.exp (-z.re * t) * (-z.re) / (-z.re) = Real.exp (-z.re * t) :=
        mul_div_cancel_right₀ _ hpos.ne'
      rwa [heq] at h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 T)]
    simp [sub_div]
  have hnorm_gT : ‖gT f T z‖ ≤ B * Real.exp (-z.re * T) / (-z.re) := by
    calc ‖gT f T z‖
        ≤ ∫ t : ℝ in (0 : ℝ)..T, ‖f t * Complex.exp (-z * t)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hT
      _ ≤ ∫ t : ℝ in (0 : ℝ)..T, B * Real.exp (-z.re * t) := by
          rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
          refine setIntegral_mono_on
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hint_norm)
            (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul B).integrableOn_Ioc)
            measurableSet_Ioc fun t ht => ?_
          rw [norm_mul, Complex.norm_exp]
          have hre : (-z * (t : ℂ)).re = -z.re * t := by simp
          rw [hre]
          exact mul_le_mul_of_nonneg_right (hf_bound t ht.1) (Real.exp_pos _).le
      _ = B * ((Real.exp (-z.re * T) - 1) / (-z.re)) := by
          rw [intervalIntegral.integral_const_mul, hint_exp]
      _ ≤ B * (Real.exp (-z.re * T) / (-z.re)) := by
          refine mul_le_mul_of_nonneg_left ?_ hB
          exact div_le_div_of_nonneg_right (by linarith) hpos.le
      _ = B * Real.exp (-z.re * T) / (-z.re) := by ring
  rw [norm_mul, Complex.norm_exp]
  have hreT : ((T : ℂ) * z).re = T * z.re := by simp
  rw [hreT]
  calc ‖gT f T z‖ * Real.exp (T * z.re)
      ≤ (B * Real.exp (-z.re * T) / (-z.re)) * Real.exp (T * z.re) :=
        mul_le_mul_of_nonneg_right hnorm_gT (Real.exp_pos _).le
    _ = B / (-z.re) := by
        rw [mul_div_right_comm, mul_assoc, ← Real.exp_add]
        have : -z.re * T + T * z.re = 0 := by ring
        rw [this, Real.exp_zero, mul_one]

lemma weight_bound_horiz {R x y : ℝ} (hR : 0 < R) (hx : |x| ≤ R) (hy : y = R ∨ y = -R) :
    ‖(1 + ((x : ℂ) + (y : ℂ) * I) ^ 2 / (R : ℂ) ^ 2) / ((x : ℂ) + (y : ℂ) * I)‖ ≤
      3 * |x| / R ^ 2 := by
  have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hy2 : (y : ℂ) ^ 2 = (R : ℂ) ^ 2 := by rcases hy with rfl | rfl <;> simp
  have hnum : 1 + ((x : ℂ) + (y : ℂ) * I) ^ 2 / (R : ℂ) ^ 2 =
      (x : ℂ) * ((x : ℂ) + 2 * (y : ℂ) * I) / (R : ℂ) ^ 2 := by
    field_simp [hRne]
    linear_combination -hy2 + (y : ℂ) ^ 2 * Complex.I_sq
  have hnorm_num : ‖1 + ((x : ℂ) + (y : ℂ) * I) ^ 2 / (R : ℂ) ^ 2‖ ≤ 3 * |x| / R := by
    rw [hnum, norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_real, Real.norm_of_nonneg hR.le]
    have htri : ‖(x : ℂ) + 2 * (y : ℂ) * I‖ ≤ 3 * R := by
      calc ‖(x : ℂ) + 2 * (y : ℂ) * I‖
          ≤ ‖(x : ℂ)‖ + ‖2 * (y : ℂ) * I‖ := norm_add_le _ _
        _ = |x| + 2 * |y| := by
            rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_mul,
              Complex.norm_I, mul_one, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ 3 * R := by
            have habsy : |y| = R := by rcases hy with rfl | rfl <;> simp [abs_of_pos hR]
            linarith
    calc |x| * ‖(x : ℂ) + 2 * (y : ℂ) * I‖ / R ^ 2
        ≤ |x| * (3 * R) / R ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htri (abs_nonneg x)) (sq_nonneg R)
      _ = 3 * |x| / R := by field_simp [hR.ne']
  have hden : R ≤ ‖(x : ℂ) + (y : ℂ) * I‖ := by
    have him : |((x : ℂ) + (y : ℂ) * I).im| = R := by
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, mul_zero,
        Complex.ofReal_re, Complex.I_im, mul_one, zero_add]
      rcases hy with rfl | rfl <;> simp [abs_of_pos hR]
    rw [← him]
    exact Complex.abs_im_le_norm _
  rw [norm_div]
  calc ‖1 + ((x : ℂ) + (y : ℂ) * I) ^ 2 / (R : ℂ) ^ 2‖ / ‖(x : ℂ) + (y : ℂ) * I‖
      ≤ (3 * |x| / R) / R := by
        exact div_le_div₀ (by positivity) hnorm_num hR hden
    _ = 3 * |x| / R ^ 2 := by rw [div_div, sq]

lemma weight_bound_vert {R x y : ℝ} (hR : 0 < R) (hy : |y| ≤ R) (hx : x = R ∨ x = -R) :
    ‖(1 + ((x : ℂ) + (y : ℂ) * I) ^ 2 / (R : ℂ) ^ 2) / ((x : ℂ) + (y : ℂ) * I)‖ ≤
      3 / R := by
  have hnorm_sq : ‖(x : ℂ) + (y : ℂ) * I‖ ^ 2 ≤ 2 * R ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im,
      zero_add]
    have hx2 : x * x = R ^ 2 := by rcases hx with rfl | rfl <;> ring
    have hy2 : y * y ≤ R ^ 2 := by
      rw [← sq, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg y) hy 2
    linarith
  have hnum : ‖1 + ((x : ℂ) + (y : ℂ) * I) ^ 2 / (R : ℂ) ^ 2‖ ≤ 3 := by
    calc ‖1 + ((x : ℂ) + (y : ℂ) * I) ^ 2 / (R : ℂ) ^ 2‖
        ≤ ‖(1 : ℂ)‖ + ‖((x : ℂ) + (y : ℂ) * I) ^ 2 / (R : ℂ) ^ 2‖ := norm_add_le _ _
      _ = 1 + ‖(x : ℂ) + (y : ℂ) * I‖ ^ 2 / R ^ 2 := by
          rw [norm_one, norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le]
      _ ≤ 1 + (2 * R ^ 2) / R ^ 2 := by
          gcongr
      _ = 3 := by field_simp [hR.ne']; ring
  have hden : R ≤ ‖(x : ℂ) + (y : ℂ) * I‖ := by
    have hre : |((x : ℂ) + (y : ℂ) * I).re| = R := by
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
      rcases hx with rfl | rfl <;> simp [abs_of_pos hR]
    rw [← hre]
    exact Complex.abs_re_le_norm _
  rw [norm_div]
  exact div_le_div₀ (by norm_num) hnum hR hden

theorem newman_tauberian
    {f : ℝ → ℂ} {g : ℂ → ℂ} {B : ℝ}
    (hB : 0 ≤ B)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioi 0)))
    (hf_bound : ∀ t ∈ Set.Ioi (0 : ℝ), ‖f t‖ ≤ B)
    (hg_holo : ∀ z : ℂ, 0 ≤ z.re → AnalyticAt ℂ g z)
    (hg_eq : ∀ z : ℂ, 0 < z.re → g z = ∫ t in Set.Ioi (0 : ℝ), f t * Complex.exp (-z * t)) :
    Tendsto (fun T : ℝ => ∫ t in (0 : ℝ)..T, f t) atTop (𝓝 (g 0)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let R : ℝ := max 1 (24 * B / (Real.pi * ε) + 1)
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hR_big : 24 * B / (2 * Real.pi * R) < ε / 2 := by
    have h1 : 24 * B / (Real.pi * ε) < R :=
      lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    have hpi : 0 < Real.pi := Real.pi_pos
    rw [div_lt_iff₀ (by positivity)]
    have h2 := (div_lt_iff₀ (by positivity)).mp h1
    nlinarith
  have hU_open : IsOpen {z : ℂ | AnalyticAt ℂ g z} := isOpen_analyticAt ℂ g
  have hK_comp : IsCompact (Set.Icc 0 R ×ℂ Set.Icc (-R) R) :=
    isCompact_Icc.reProdIm isCompact_Icc
  have hK_sub : Set.Icc 0 R ×ℂ Set.Icc (-R) R ⊆ {z : ℂ | AnalyticAt ℂ g z} :=
    fun z hz => hg_holo z hz.1.1
  obtain ⟨r, hr_pos, hr_sub⟩ := hK_comp.exists_thickening_subset_open hU_open hK_sub
  let δ : ℝ := min (r / 2) (R / 2)
  have hδ : 0 < δ := lt_min (half_pos hr_pos) (half_pos hR)
  have hδ_lt_R : δ < R := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hR)
  have hrect_sub : Set.Icc (-δ) R ×ℂ Set.Icc (-R) R ⊆ {z : ℂ | AnalyticAt ℂ g z} := by
    intro z hz
    refine hr_sub ?_
    rw [Metric.mem_thickening_iff]
    by_cases hre : 0 ≤ z.re
    · exact ⟨z, ⟨⟨hre, hz.1.2⟩, hz.2⟩, by simp [hr_pos]⟩
    · refine ⟨(0 : ℝ) + (z.im : ℂ) * I, ⟨⟨by simp, by simp [hR.le]⟩, by simpa using hz.2⟩, ?_⟩
      rw [Complex.dist_eq]
      have hsub : z - ((0 : ℝ) + (z.im : ℂ) * I) = (z.re : ℂ) := by
        apply Complex.ext <;> simp
      rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (lt_of_not_ge hre)]
      have h1 : -z.re ≤ δ := by linarith [hz.1.1]
      have h2 : δ ≤ r / 2 := min_le_left _ _
      linarith
  have hg_diff : DifferentiableOn ℂ g (Set.Icc (-δ) R ×ℂ Set.Icc (-R) R) :=
    fun z hz => (hrect_sub hz).differentiableAt.differentiableWithinAt
  have hg_cont : ContinuousOn g (Set.Icc (-δ) R ×ℂ Set.Icc (-R) R) := hg_diff.continuousOn
  let q : ℂ → ℂ := fun z => g z * (1 + z ^ 2 / (R : ℂ) ^ 2) / z
  have hq_cont_horiz : ∀ y : ℝ, y = R ∨ y = -R →
      ContinuousOn (fun x : ℝ => q (x + y * I)) (Set.Icc (-δ) 0) := by
    intro y hy
    have hne : ∀ x : ℝ, (x : ℂ) + (y : ℂ) * I ≠ 0 := by
      intro x h; have := congr_arg Complex.im h; simp at this
      rcases hy with rfl | rfl <;> linarith
    have hmap : ContinuousOn (fun x : ℝ => (x : ℂ) + (y : ℂ) * I) (Set.Icc (-δ) 0) :=
      (Complex.continuous_ofReal.add continuous_const).continuousOn
    have hsub : Set.MapsTo (fun x : ℝ => (x : ℂ) + (y : ℂ) * I)
        (Set.Icc (-δ) 0) (Set.Icc (-δ) R ×ℂ Set.Icc (-R) R) := by
      intro x hx
      refine ⟨⟨by simpa using hx.1, by simp; linarith [hx.2, hR]⟩, ?_⟩
      rcases hy with rfl | rfl <;> simp <;> linarith
    exact ((hg_cont.comp hmap hsub).mul
      (continuousOn_const.add ((hmap.pow 2).div_const _))).div hmap (fun x _ => hne x)
  have hq_cont_vert : ContinuousOn (fun y : ℝ => q (-δ + y * I)) (Set.Icc (-R) R) := by
    have hne : ∀ y : ℝ, (-(δ : ℂ) + (y : ℂ) * I) ≠ 0 := by
      intro y h; have := congr_arg Complex.re h; simp at this; linarith
    have hmap : ContinuousOn (fun y : ℝ => (-(δ : ℂ) + (y : ℂ) * I)) (Set.Icc (-R) R) :=
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
    have hsub : Set.MapsTo (fun y : ℝ => (-(δ : ℂ) + (y : ℂ) * I))
        (Set.Icc (-R) R) (Set.Icc (-δ) R ×ℂ Set.Icc (-R) R) := by
      intro y hy
      exact ⟨⟨by simp, by simp; linarith⟩, by simpa using hy⟩
    exact ((hg_cont.comp hmap hsub).mul
      (continuousOn_const.add ((hmap.pow 2).div_const _))).div hmap (fun y _ => hne y)
  obtain ⟨M1, hM1⟩ := isCompact_Icc.exists_bound_of_continuousOn (hq_cont_horiz (-R) (Or.inr rfl))
  obtain ⟨M2, hM2⟩ := isCompact_Icc.exists_bound_of_continuousOn (hq_cont_horiz R (Or.inl rfl))
  obtain ⟨M3, hM3⟩ := isCompact_Icc.exists_bound_of_continuousOn hq_cont_vert
  let Mg : ℝ := max 0 (max M1 (max M2 M3))
  have hMg_nonneg : 0 ≤ Mg := le_max_left _ _
  have hMg1 : ∀ x ∈ Set.Icc (-δ) 0, ‖q (x + (-R : ℝ) * I)‖ ≤ Mg := fun x hx =>
    (hM1 x hx).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hMg2 : ∀ x ∈ Set.Icc (-δ) 0, ‖q (x + (R : ℝ) * I)‖ ≤ Mg := fun x hx =>
    (hM2 x hx).trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have hMg3 : ∀ y ∈ Set.Icc (-R) R, ‖q (-δ + y * I)‖ ≤ Mg := fun y hy =>
    (hM3 y hy).trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have hmain_bound : ∀ T : ℝ, 1 ≤ T →
      2 * Real.pi * ‖g 0 - gT f T 0‖ ≤
        24 * B / R + 2 * Mg / T + 2 * R * Mg * Real.exp (-T * δ) := by
    intro T hT1
    have hT0 : 0 ≤ T := by linarith
    have hTpos : 0 < T := by linarith
    let W : ℂ → ℂ := fun z => Complex.exp (T * z) * (1 + z ^ 2 / (R : ℂ) ^ 2)
    have hW_diff : Differentiable ℂ W :=
      (Complex.differentiable_exp.comp (differentiable_id.const_mul (T : ℂ))).mul
        (differentiable_const 1 |>.add ((differentiable_pow 2).div_const _))
    have hgT_diff : Differentiable ℂ (gT f T) := differentiable_gT hB hT0 hf_meas hf_bound
    let H : ℂ → ℂ := fun z => (g z - gT f T z) * W z
    have hH_diff : DifferentiableOn ℂ H (Set.Icc (-δ) R ×ℂ Set.Icc (-R) R) :=
      (hg_diff.sub hgT_diff.differentiableOn).mul hW_diff.differentiableOn
    have hcauchy := rectInt_div_id_eq hδ hR hH_diff
    have hH0 : H 0 = g 0 - gT f T 0 := by simp [H, W]
    rw [hH0] at hcauchy
    let K : ℂ → ℂ := fun z => gT f T z * W z / z
    have hK_diff : DifferentiableOn ℂ K (Set.Icc (-R) (-δ) ×ℂ Set.Icc (-R) R) := by
      refine (hgT_diff.differentiableOn.mul hW_diff.differentiableOn).div
        differentiableOn_id fun z hz h0 => ?_
      have hre : z.re ≤ -δ := hz.1.2
      rw [h0, Complex.zero_re] at hre
      linarith
    have hK_zero : rectInt K (-R) (-δ) (-R) R = 0 :=
      rectInt_eq_zero_of_differentiableOn (by linarith) (by linarith) hK_diff
    have hH_cont_horiz : ∀ y : ℝ, y = R ∨ y = -R →
        ContinuousOn (fun x : ℝ => H (x + y * I) / (x + y * I)) (Set.Icc (-δ) R) := by
      intro y hy
      have hne : ∀ x : ℝ, (x : ℂ) + (y : ℂ) * I ≠ 0 := by
        intro x h; have := congr_arg Complex.im h; simp at this
        rcases hy with rfl | rfl <;> linarith
      have hmap : ContinuousOn (fun x : ℝ => (x : ℂ) + (y : ℂ) * I) (Set.Icc (-δ) R) :=
        (Complex.continuous_ofReal.add continuous_const).continuousOn
      have hsub : Set.MapsTo (fun x : ℝ => (x : ℂ) + (y : ℂ) * I)
          (Set.Icc (-δ) R) (Set.Icc (-δ) R ×ℂ Set.Icc (-R) R) := by
        intro x hx
        exact ⟨by simpa using hx, by rcases hy with rfl | rfl <;> simp <;> linarith⟩
      exact (hH_diff.continuousOn.comp hmap hsub).div hmap (fun x _ => hne x)
    have hK_cont_horiz : ∀ y : ℝ, y = R ∨ y = -R →
        Continuous (fun x : ℝ => K (x + y * I)) := by
      intro y hy
      have hne : ∀ x : ℝ, (x : ℂ) + (y : ℂ) * I ≠ 0 := by
        intro x h; have := congr_arg Complex.im h; simp at this
        rcases hy with rfl | rfl <;> linarith
      have hmap : Continuous (fun x : ℝ => (x : ℂ) + (y : ℂ) * I) :=
        Complex.continuous_ofReal.add continuous_const
      exact ((hgT_diff.continuous.comp hmap).mul (hW_diff.continuous.comp hmap)).div hmap hne
    have hqW_cont_horiz : ∀ y : ℝ, y = R ∨ y = -R →
        ContinuousOn (fun x : ℝ => g (x + y * I) * W (x + y * I) / (x + y * I)) (Set.Icc (-δ) 0) := by
      intro y hy
      have hexp : ContinuousOn (fun x : ℝ => Complex.exp ((T : ℂ) * ((x : ℂ) + (y : ℂ) * I)))
          (Set.Icc (-δ) 0) := by fun_prop
      refine ((hq_cont_horiz y hy).mul hexp).congr fun x _ => ?_
      simp only [Pi.mul_apply]
      dsimp only [q, W]
      ring
    have hsplit_bot : ∫ x : ℝ in (-δ)..R, H (x + (-R : ℝ) * I) / (x + (-R : ℝ) * I) =
        (∫ x : ℝ in (-δ)..0, g (x + (-R : ℝ) * I) * W (x + (-R : ℝ) * I) / (x + (-R : ℝ) * I)) -
        (∫ x : ℝ in (-δ)..0, K (x + (-R : ℝ) * I)) +
        (∫ x : ℝ in (0 : ℝ)..R, H (x + (-R : ℝ) * I) / (x + (-R : ℝ) * I)) := by
      have hc := hH_cont_horiz (-R) (Or.inr rfl)
      rw [← intervalIntegral.integral_add_adjacent_intervals
          ((hc.mono (Set.Icc_subset_Icc_right hR.le)).intervalIntegrable_of_Icc (by linarith))
          ((hc.mono (Set.Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc hR.le)]
      congr 1
      have hsub_eq : ∀ x : ℝ, H (x + (-R : ℝ) * I) / (x + (-R : ℝ) * I) =
          g (x + (-R : ℝ) * I) * W (x + (-R : ℝ) * I) / (x + (-R : ℝ) * I) -
          K (x + (-R : ℝ) * I) := by
        intro x; dsimp only [H, K]; ring
      simp_rw [hsub_eq]
      exact intervalIntegral.integral_sub
        ((hqW_cont_horiz (-R) (Or.inr rfl)).intervalIntegrable_of_Icc (by linarith))
        ((hK_cont_horiz (-R) (Or.inr rfl)).intervalIntegrable _ _)
    have hsplit_top : ∫ x : ℝ in (-δ)..R, H (x + (R : ℝ) * I) / (x + (R : ℝ) * I) =
        (∫ x : ℝ in (-δ)..0, g (x + (R : ℝ) * I) * W (x + (R : ℝ) * I) / (x + (R : ℝ) * I)) -
        (∫ x : ℝ in (-δ)..0, K (x + (R : ℝ) * I)) +
        (∫ x : ℝ in (0 : ℝ)..R, H (x + (R : ℝ) * I) / (x + (R : ℝ) * I)) := by
      have hc := hH_cont_horiz R (Or.inl rfl)
      rw [← intervalIntegral.integral_add_adjacent_intervals
          ((hc.mono (Set.Icc_subset_Icc_right hR.le)).intervalIntegrable_of_Icc (by linarith))
          ((hc.mono (Set.Icc_subset_Icc_left (by linarith))).intervalIntegrable_of_Icc hR.le)]
      congr 1
      have hsub_eq : ∀ x : ℝ, H (x + (R : ℝ) * I) / (x + (R : ℝ) * I) =
          g (x + (R : ℝ) * I) * W (x + (R : ℝ) * I) / (x + (R : ℝ) * I) -
          K (x + (R : ℝ) * I) := by
        intro x; dsimp only [H, K]; ring
      simp_rw [hsub_eq]
      exact intervalIntegral.integral_sub
        ((hqW_cont_horiz R (Or.inl rfl)).intervalIntegrable_of_Icc (by linarith))
        ((hK_cont_horiz R (Or.inl rfl)).intervalIntegrable _ _)
    have hsplit_left : ∫ y : ℝ in (-R)..R, H (-δ + y * I) / (-δ + y * I) =
        (∫ y : ℝ in (-R)..R, g (-δ + y * I) * W (-δ + y * I) / (-δ + y * I)) -
        (∫ y : ℝ in (-R)..R, K (-δ + y * I)) := by
      have hsub_eq : ∀ y : ℝ, H (-δ + y * I) / (-δ + y * I) =
          g (-δ + y * I) * W (-δ + y * I) / (-δ + y * I) - K (-δ + y * I) := by
        intro y; dsimp only [H, K]; ring
      simp_rw [hsub_eq]
      have hqW_vert : ContinuousOn (fun y : ℝ => g (-δ + y * I) * W (-δ + y * I) / (-δ + y * I))
          (Set.Icc (-R) R) := by
        have hexp : ContinuousOn (fun y : ℝ => Complex.exp ((T : ℂ) * (-(δ : ℂ) + (y : ℂ) * I)))
            (Set.Icc (-R) R) := by fun_prop
        refine (hq_cont_vert.mul hexp).congr fun y _ => ?_
        simp only [Pi.mul_apply]
        dsimp only [q, W]
        ring
      have hK_vert : Continuous (fun y : ℝ => K (-δ + y * I)) := by
        have hne : ∀ y : ℝ, (-(δ : ℂ) + (y : ℂ) * I) ≠ 0 := by
          intro y h; have := congr_arg Complex.re h; simp at this; linarith
        have hmap : Continuous (fun y : ℝ => (-(δ : ℂ) + (y : ℂ) * I)) :=
          continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
        exact ((hgT_diff.continuous.comp hmap).mul (hW_diff.continuous.comp hmap)).div hmap hne
      exact intervalIntegral.integral_sub
        (hqW_vert.intervalIntegrable_of_Icc (by linarith))
        (hK_vert.intervalIntegrable _ _)
    have hK_comb_bot : (∫ x : ℝ in (-R)..(-δ), K (x + (-R : ℝ) * I)) +
        (∫ x : ℝ in (-δ)..0, K (x + (-R : ℝ) * I)) =
        ∫ x : ℝ in (-R)..0, K (x + (-R : ℝ) * I) :=
      intervalIntegral.integral_add_adjacent_intervals
        ((hK_cont_horiz (-R) (Or.inr rfl)).intervalIntegrable _ _)
        ((hK_cont_horiz (-R) (Or.inr rfl)).intervalIntegrable _ _)
    have hK_comb_top : (∫ x : ℝ in (-R)..(-δ), K (x + (R : ℝ) * I)) +
        (∫ x : ℝ in (-δ)..0, K (x + (R : ℝ) * I)) =
        ∫ x : ℝ in (-R)..0, K (x + (R : ℝ) * I) :=
      intervalIntegral.integral_add_adjacent_intervals
        ((hK_cont_horiz R (Or.inl rfl)).intervalIntegrable _ _)
        ((hK_cont_horiz R (Or.inl rfl)).intervalIntegrable _ _)
    have hdecomp : 2 * Real.pi * I * (g 0 - gT f T 0) =
        ((∫ x : ℝ in (0 : ℝ)..R, H (x + (-R : ℝ) * I) / (x + (-R : ℝ) * I)) -
         (∫ x : ℝ in (0 : ℝ)..R, H (x + (R : ℝ) * I) / (x + (R : ℝ) * I)) +
         I * (∫ y : ℝ in (-R)..R, H (R + y * I) / (R + y * I))) +
        ((∫ x : ℝ in (-δ)..0, g (x + (-R : ℝ) * I) * W (x + (-R : ℝ) * I) / (x + (-R : ℝ) * I)) -
         (∫ x : ℝ in (-δ)..0, g (x + (R : ℝ) * I) * W (x + (R : ℝ) * I) / (x + (R : ℝ) * I)) -
         I * (∫ y : ℝ in (-R)..R, g (-δ + y * I) * W (-δ + y * I) / (-δ + y * I))) -
        ((∫ x : ℝ in (-R)..0, K (x + (-R : ℝ) * I)) -
         (∫ x : ℝ in (-R)..0, K (x + (R : ℝ) * I)) -
         I * (∫ y : ℝ in (-R)..R, K (-R + y * I))) := by
      dsimp only [rectInt] at hcauchy hK_zero
      simp only [Complex.ofReal_neg] at hcauchy hK_zero hsplit_bot hsplit_top hsplit_left hK_comb_bot hK_comb_top ⊢
      linear_combination -hcauchy + hsplit_bot - hsplit_top - I * hsplit_left + hK_zero - hK_comb_bot + hK_comb_top
    -- Bound 1: right piece
    have hb_R_horiz : ∀ y : ℝ, y = R ∨ y = -R →
        ‖∫ x : ℝ in (0 : ℝ)..R, H (x + y * I) / (x + y * I)‖ ≤ 3 * B / R := by
      intro y hy
      have hpt : ∀ x ∈ Set.uIoc 0 R, ‖H (x + y * I) / (x + y * I)‖ ≤ 3 * B / R ^ 2 := by
        intro x hx
        rw [Set.uIoc_of_le hR.le] at hx
        have hxpos : 0 < x := hx.1
        have hre : ((x : ℂ) + (y : ℂ) * I).re = x := by simp
        have hrew : H (x + y * I) / (x + y * I) =
            ((g (x + y * I) - gT f T (x + y * I)) * Complex.exp (T * (x + y * I))) *
            ((1 + ((x : ℂ) + (y : ℂ) * I) ^ 2 / (R : ℂ) ^ 2) / ((x : ℂ) + (y : ℂ) * I)) := by
          dsimp only [H, W]; ring
        rw [hrew, norm_mul]
        have h1 := tail_bound_right hB hT0 hf_meas hf_bound hg_eq (z := x + y * I) (by rw [hre]; exact hxpos)
        rw [hre] at h1
        have h2 := weight_bound_horiz hR (by rw [abs_of_pos hxpos]; exact hx.2) hy
        rw [abs_of_pos hxpos] at h2
        calc ‖(g (x + y * I) - gT f T (x + y * I)) * Complex.exp (T * (x + y * I))‖ *
              ‖(1 + ((x : ℂ) + (y : ℂ) * I) ^ 2 / (R : ℂ) ^ 2) / ((x : ℂ) + (y : ℂ) * I)‖
            ≤ (B / x) * (3 * x / R ^ 2) :=
              mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
          _ = 3 * B / R ^ 2 := by field_simp [hxpos.ne']
      calc ‖∫ x : ℝ in (0 : ℝ)..R, H (x + y * I) / (x + y * I)‖
          ≤ (3 * B / R ^ 2) * |R - 0| := intervalIntegral.norm_integral_le_of_norm_le_const hpt
        _ = 3 * B / R := by rw [sub_zero, abs_of_pos hR]; field_simp [hR.ne']
    have hb_R_vert : ‖∫ y : ℝ in (-R)..R, H (R + y * I) / (R + y * I)‖ ≤ 6 * B / R := by
      have hpt : ∀ y ∈ Set.uIoc (-R) R, ‖H (R + y * I) / (R + y * I)‖ ≤ 3 * B / R ^ 2 := by
        intro y hy
        rw [Set.uIoc_of_le (by linarith)] at hy
        have hre : ((R : ℂ) + (y : ℂ) * I).re = R := by simp
        have hrew : H (R + y * I) / (R + y * I) =
            ((g (R + y * I) - gT f T (R + y * I)) * Complex.exp (T * (R + y * I))) *
            ((1 + ((R : ℂ) + (y : ℂ) * I) ^ 2 / (R : ℂ) ^ 2) / ((R : ℂ) + (y : ℂ) * I)) := by
          dsimp only [H, W]; ring
        rw [hrew, norm_mul]
        have h1 := tail_bound_right hB hT0 hf_meas hf_bound hg_eq (z := R + y * I) (by rw [hre]; exact hR)
        rw [hre] at h1
        have h2 := weight_bound_vert hR (abs_le.mpr ⟨hy.1.le, hy.2⟩) (Or.inl rfl)
        calc _ ≤ (B / R) * (3 / R) := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
          _ = 3 * B / R ^ 2 := by ring
      calc ‖∫ y : ℝ in (-R)..R, H (R + y * I) / (R + y * I)‖
          ≤ (3 * B / R ^ 2) * |R - (-R)| := intervalIntegral.norm_integral_le_of_norm_le_const hpt
        _ = 6 * B / R := by
            rw [sub_neg_eq_add, show R + R = 2 * R by ring, abs_of_pos (by linarith)]
            field_simp [hR.ne']; ring
    -- Bound 2: K piece (left rectangle x ∈ [-R, 0])
    have hb_K_horiz : ∀ y : ℝ, y = R ∨ y = -R →
        ‖∫ x : ℝ in (-R)..0, K (x + y * I)‖ ≤ 3 * B / R := by
      intro y hy
      have hpt : ∀ x ∈ Set.uIoc (-R) 0, ‖K (x + y * I)‖ ≤ 3 * B / R ^ 2 := by
        intro x hx
        rw [Set.uIoc_of_le (by linarith)] at hx
        rcases eq_or_lt_of_le hx.2 with rfl | hxneg
        · have hzeroW : 1 + ((0 : ℂ) + (y : ℂ) * I) ^ 2 / (R : ℂ) ^ 2 = 0 := by
            have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
            have hy2 : (y : ℂ) ^ 2 = (R : ℂ) ^ 2 := by rcases hy with rfl | rfl <;> simp
            simp only [zero_add, mul_pow, Complex.I_sq, mul_neg, mul_one, hy2, neg_div,
              div_self (pow_ne_zero 2 hRne), add_neg_cancel]
          have hK0 : K ((0 : ℝ) + y * I) = 0 := by
            dsimp only [K, W]
            rw [Complex.ofReal_zero, hzeroW, mul_zero, mul_zero, zero_div]
          rw [hK0, norm_zero]
          positivity
        · have hre : ((x : ℂ) + (y : ℂ) * I).re = x := by simp
          have hrew : K (x + y * I) =
              (gT f T (x + y * I) * Complex.exp (T * (x + y * I))) *
              ((1 + ((x : ℂ) + (y : ℂ) * I) ^ 2 / (R : ℂ) ^ 2) / ((x : ℂ) + (y : ℂ) * I)) := by
            dsimp only [K, W]; ring
          rw [hrew, norm_mul]
          have h1 := gT_bound_left hB hT0 hf_meas hf_bound (z := x + y * I) (by rw [hre]; exact hxneg)
          rw [hre] at h1
          have h2 := weight_bound_horiz hR (abs_le.mpr ⟨hx.1.le, by linarith⟩) hy
          rw [abs_of_neg hxneg] at h2
          have hnxpos : 0 < -x := neg_pos.mpr hxneg
          calc _ ≤ (B / (-x)) * (3 * (-x) / R ^ 2) :=
                mul_le_mul h1 h2 (norm_nonneg _) (div_nonneg hB hnxpos.le)
            _ = 3 * B / R ^ 2 := by
                field_simp [hxneg.ne, hR.ne']
      calc ‖∫ x : ℝ in (-R)..0, K (x + y * I)‖
          ≤ (3 * B / R ^ 2) * |0 - (-R)| := intervalIntegral.norm_integral_le_of_norm_le_const hpt
        _ = 3 * B / R := by rw [sub_neg_eq_add, zero_add, abs_of_pos hR]; field_simp [hR.ne']
    have hb_K_vert : ‖∫ y : ℝ in (-R)..R, K (-R + y * I)‖ ≤ 6 * B / R := by
      have hpt : ∀ y ∈ Set.uIoc (-R) R, ‖K (-R + y * I)‖ ≤ 3 * B / R ^ 2 := by
        intro y hy
        rw [Set.uIoc_of_le (by linarith)] at hy
        have hre : ((-(R : ℂ)) + (y : ℂ) * I).re = -R := by simp
        have hrew : K (-R + y * I) =
            (gT f T (-R + y * I) * Complex.exp (T * (-R + y * I))) *
            ((1 + ((-(R : ℂ)) + (y : ℂ) * I) ^ 2 / (R : ℂ) ^ 2) / ((-(R : ℂ)) + (y : ℂ) * I)) := by
          dsimp only [K, W]; ring
        rw [hrew, norm_mul]
        have h1 := gT_bound_left hB hT0 hf_meas hf_bound (z := -R + y * I) (by rw [hre]; linarith)
        rw [hre, neg_neg] at h1
        have h2 := weight_bound_vert hR (abs_le.mpr ⟨hy.1.le, hy.2⟩) (Or.inr rfl)
        simp only [Complex.ofReal_neg] at h2
        calc _ ≤ (B / R) * (3 / R) := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
          _ = 3 * B / R ^ 2 := by ring
      calc ‖∫ y : ℝ in (-R)..R, K (-R + y * I)‖
          ≤ (3 * B / R ^ 2) * |R - (-R)| := intervalIntegral.norm_integral_le_of_norm_le_const hpt
        _ = 6 * B / R := by
            rw [sub_neg_eq_add, show R + R = 2 * R by ring, abs_of_pos (by linarith)]
            field_simp [hR.ne']; ring
    -- Bound 3: g piece (left edges x ∈ [-δ, 0])
    have hint_exp_neg : ∫ x : ℝ in (-δ)..0, Real.exp (T * x) ≤ 1 / T := by
      have hderiv : ∀ x : ℝ, HasDerivAt (fun s : ℝ => Real.exp (T * s) / T) (Real.exp (T * x)) x := by
        intro x
        have h1 : HasDerivAt (fun s : ℝ => T * s) T x := by simpa using (hasDerivAt_id x).const_mul T
        have h2 := (h1.exp).div_const T
        have heq : Real.exp (T * x) * T / T = Real.exp (T * x) := mul_div_cancel_right₀ _ hTpos.ne'
        rwa [heq] at h2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
      rw [mul_zero, Real.exp_zero, ← sub_div]
      exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (T * (-δ))]) hTpos.le
    have hb_g_horiz : ∀ y : ℝ, y = R ∨ y = -R →
        ‖∫ x : ℝ in (-δ)..0, g (x + y * I) * W (x + y * I) / (x + y * I)‖ ≤ Mg / T := by
      intro y hy
      calc ‖∫ x : ℝ in (-δ)..0, g (x + y * I) * W (x + y * I) / (x + y * I)‖
          ≤ ∫ x : ℝ in (-δ)..0, ‖g (x + y * I) * W (x + y * I) / (x + y * I)‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by linarith)
        _ ≤ ∫ x : ℝ in (-δ)..0, Mg * Real.exp (T * x) := by
            refine intervalIntegral.integral_mono_on (by linarith)
              ((hqW_cont_horiz y hy).norm.intervalIntegrable_of_Icc (by linarith))
              (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul Mg).intervalIntegrable _ _)
              fun x hx => ?_
            have hrew : g (x + y * I) * W (x + y * I) / (x + y * I) =
                q (x + y * I) * Complex.exp (T * (x + y * I)) := by dsimp only [q, W]; ring
            rw [hrew, norm_mul, Complex.norm_exp]
            have hre : ((T : ℂ) * ((x : ℂ) + (y : ℂ) * I)).re = T * x := by simp
            rw [hre]
            have hqle : ‖q (x + y * I)‖ ≤ Mg := by
              rcases hy with rfl | rfl
              · exact hMg2 x hx
              · exact hMg1 x hx
            exact mul_le_mul_of_nonneg_right hqle (Real.exp_pos _).le
        _ = Mg * ∫ x : ℝ in (-δ)..0, Real.exp (T * x) := intervalIntegral.integral_const_mul _ _
        _ ≤ Mg * (1 / T) := mul_le_mul_of_nonneg_left hint_exp_neg hMg_nonneg
        _ = Mg / T := by ring
    have hb_g_vert : ‖∫ y : ℝ in (-R)..R, g (-δ + y * I) * W (-δ + y * I) / (-δ + y * I)‖ ≤
        2 * R * Mg * Real.exp (-T * δ) := by
      have hpt : ∀ y ∈ Set.uIoc (-R) R,
          ‖g (-δ + y * I) * W (-δ + y * I) / (-δ + y * I)‖ ≤ Mg * Real.exp (-T * δ) := by
        intro y hy
        rw [Set.uIoc_of_le (by linarith)] at hy
        have hrew : g (-δ + y * I) * W (-δ + y * I) / (-δ + y * I) =
            q (-δ + y * I) * Complex.exp (T * (-δ + y * I)) := by dsimp only [q, W]; ring
        rw [hrew, norm_mul, Complex.norm_exp]
        have hre : ((T : ℂ) * (-(δ : ℂ) + (y : ℂ) * I)).re = -T * δ := by simp
        rw [hre]
        exact mul_le_mul_of_nonneg_right (hMg3 y ⟨hy.1.le, hy.2⟩) (Real.exp_pos _).le
      calc ‖∫ y : ℝ in (-R)..R, g (-δ + y * I) * W (-δ + y * I) / (-δ + y * I)‖
          ≤ (Mg * Real.exp (-T * δ)) * |R - (-R)| :=
            intervalIntegral.norm_integral_le_of_norm_le_const hpt
        _ = 2 * R * Mg * Real.exp (-T * δ) := by
            rw [sub_neg_eq_add, show R + R = 2 * R by ring, abs_of_pos (by linarith)]
            ring
    have hlhs_norm : ‖2 * Real.pi * I * (g 0 - gT f T 0)‖ = 2 * Real.pi * ‖g 0 - gT f T 0‖ := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    rw [← hlhs_norm, hdecomp]
    have hnorm_I : ∀ w : ℂ, ‖I * w‖ = ‖w‖ := fun w => by rw [norm_mul, Complex.norm_I, one_mul]
    have h1 := hb_R_horiz (-R) (Or.inr rfl)
    have h2 := hb_R_horiz R (Or.inl rfl)
    have h3 := hb_R_vert
    have h4 := hb_g_horiz (-R) (Or.inr rfl)
    have h5 := hb_g_horiz R (Or.inl rfl)
    have h6 := hb_g_vert
    have h7 := hb_K_horiz (-R) (Or.inr rfl)
    have h8 := hb_K_horiz R (Or.inl rfl)
    have h9 := hb_K_vert
    simp only [Complex.ofReal_neg] at h1 h4 h7
    have htri : ∀ a b c d e f1 g1 h1' i1 : ℂ,
        ‖(a - b + I * c) + (d - e - I * f1) - (g1 - h1' - I * i1)‖ ≤
          ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f1‖ + ‖g1‖ + ‖h1'‖ + ‖i1‖ := by
      intro a b c d e f1 g1 h1' i1
      calc ‖(a - b + I * c) + (d - e - I * f1) - (g1 - h1' - I * i1)‖
          ≤ ‖(a - b + I * c) + (d - e - I * f1)‖ + ‖g1 - h1' - I * i1‖ := norm_sub_le _ _
        _ ≤ (‖a - b + I * c‖ + ‖d - e - I * f1‖) + (‖g1 - h1'‖ + ‖I * i1‖) := by
            gcongr; exact norm_add_le _ _; exact norm_sub_le _ _
        _ ≤ ((‖a - b‖ + ‖I * c‖) + (‖d - e‖ + ‖I * f1‖)) + ((‖g1‖ + ‖h1'‖) + ‖i1‖) := by
            rw [hnorm_I i1]
            gcongr; exact norm_add_le _ _; exact norm_sub_le _ _; exact norm_sub_le _ _
        _ ≤ ((‖a‖ + ‖b‖ + ‖c‖) + (‖d‖ + ‖e‖ + ‖f1‖)) + ((‖g1‖ + ‖h1'‖) + ‖i1‖) := by
            rw [hnorm_I c, hnorm_I f1]
            gcongr; exact norm_sub_le _ _; exact norm_sub_le _ _
        _ = ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f1‖ + ‖g1‖ + ‖h1'‖ + ‖i1‖ := by ring
    simp only [Complex.ofReal_neg]
    refine (htri _ _ _ _ _ _ _ _ _).trans ?_
    calc _ ≤ 3 * B / R + 3 * B / R + 6 * B / R + Mg / T + Mg / T +
            2 * R * Mg * Real.exp (-T * δ) + 3 * B / R + 3 * B / R + 6 * B / R := by gcongr
      _ = 24 * B / R + 2 * Mg / T + 2 * R * Mg * Real.exp (-T * δ) := by ring
  have hdecay : Tendsto (fun T : ℝ => (2 * Mg / T + 2 * R * Mg * Real.exp (-T * δ)) / (2 * Real.pi))
      atTop (𝓝 0) := by
    have ht1 : Tendsto (fun T : ℝ => 2 * Mg / T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have ht2 : Tendsto (fun T : ℝ => 2 * R * Mg * Real.exp (-T * δ)) atTop (𝓝 0) := by
      have hneg : Tendsto (fun T : ℝ => -T * δ) atTop atBot := by
        have h1 : Tendsto (fun T : ℝ => (-δ) * T) atTop atBot :=
          Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hδ) tendsto_id
        exact h1.congr (fun T => by ring)
      simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul (2 * R * Mg)
    simpa using (ht1.add ht2).div_const (2 * Real.pi)
  obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.mp hdecay) (ε / 2 - 24 * B / (2 * Real.pi * R))
    (sub_pos.mpr hR_big)
  refine ⟨max 1 T₀, fun T hT => ?_⟩
  have hT1 : 1 ≤ T := le_trans (le_max_left _ _) hT
  have hTT0 : T₀ ≤ T := le_trans (le_max_right _ _) hT
  have hdec := hT₀ T hTT0
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdec
  have hmb := hmain_bound T hT1
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hdiv : ‖g 0 - gT f T 0‖ ≤
      24 * B / (2 * Real.pi * R) + (2 * Mg / T + 2 * R * Mg * Real.exp (-T * δ)) / (2 * Real.pi) := by
    have h1 := div_le_div_of_nonneg_right hmb h2pi.le
    rw [mul_div_cancel_left₀ _ h2pi.ne'] at h1
    have h2 : (24 * B / R + 2 * Mg / T + 2 * R * Mg * Real.exp (-T * δ)) / (2 * Real.pi) =
        24 * B / (2 * Real.pi * R) + (2 * Mg / T + 2 * R * Mg * Real.exp (-T * δ)) / (2 * Real.pi) := by
      field_simp [h2pi.ne', hR.ne']
      ring
    linarith
  have hgT0 : gT f T 0 = ∫ t : ℝ in (0 : ℝ)..T, f t := by
    simp [gT]
  rw [Complex.dist_eq, norm_sub_rev, ← hgT0]
  linarith

/-! ### Section 3C: Applying Newman's Tauberian theorem to M(N) / N -> 0 -/

lemma mertens_abs_le (n : ℕ) : |mertens n| ≤ n := by
  dsimp only [mertens]
  calc |∑ m ∈ Finset.Icc 1 n, (μ m : ℝ)|
      ≤ ∑ m ∈ Finset.Icc 1 n, |(μ m : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m ∈ Finset.Icc 1 n, (1 : ℝ) := by
        refine Finset.sum_le_sum fun m _ => ?_
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m)
    _ = n := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
        have : n + 1 - 1 = n := by omega
        rw [this]

lemma mertens_sub_abs_le {m n : ℕ} (hmn : m ≤ n) : |mertens n - mertens m| ≤ (n : ℝ) - m := by
  have hunion : Finset.Icc 1 n = Finset.Icc 1 m ∪ Finset.Ioc m n := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Ioc m n) := by
    rw [Finset.disjoint_left]; intro k h1 h2
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
  have hdiff : mertens n - mertens m = ∑ k ∈ Finset.Ioc m n, (μ k : ℝ) := by
    dsimp only [mertens]
    rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]
  rw [hdiff]
  calc |∑ k ∈ Finset.Ioc m n, (μ k : ℝ)|
      ≤ ∑ k ∈ Finset.Ioc m n, |(μ k : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.Ioc m n, (1 : ℝ) := by
        refine Finset.sum_le_sum fun k _ => ?_
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := k)
    _ = (n : ℝ) - m := by
        rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one, Nat.cast_sub hmn]

noncomputable def mertensFun (t : ℝ) : ℂ := ((mertens ⌊Real.exp t⌋₊ / Real.exp t : ℝ) : ℂ)

noncomputable def invZetaShift : ℂ → ℂ :=
  Function.update (fun w : ℂ => ((w + 1) * riemannZeta (w + 1))⁻¹) 0 0

lemma analyticAt_invZetaShift {z : ℂ} (hz : 0 ≤ z.re) : AnalyticAt ℂ invZetaShift z := by
  by_cases hz0 : z = 0
  · subst hz0
    refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_
    · have hres : Tendsto (fun w : ℂ => (w + 1) * (w * riemannZeta (w + 1))) (𝓝[≠] 0) (𝓝 1) := by
        have h1 : Tendsto (fun w : ℂ => w + 1) (𝓝[≠] 0) (𝓝 (0 + 1)) :=
          (continuous_id.add continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        rw [zero_add] at h1
        have h2 : Tendsto (fun w : ℂ => w + 1) (𝓝[≠] 0) (𝓝[≠] 1) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1 ?_
          filter_upwards [self_mem_nhdsWithin] with w hw
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hw ⊢
          intro h; apply hw; linear_combination h
        have h3 := riemannZeta_residue_one.comp h2
        have h3' : Tendsto (fun w : ℂ => w * riemannZeta (w + 1)) (𝓝[≠] 0) (𝓝 1) := by
          refine h3.congr fun w => ?_
          simp only [Function.comp_apply, add_sub_cancel_right]
        simpa using h1.mul h3'
      have hne_ev : ∀ᶠ w in 𝓝[≠] (0 : ℂ), (w + 1) * (w * riemannZeta (w + 1)) ≠ 0 :=
        hres.eventually (isOpen_ne.mem_nhds one_ne_zero)
      filter_upwards [self_mem_nhdsWithin, hne_ev] with w hw hprod
      have hwne : w ≠ 0 := hw
      have hw1ne : w + 1 ≠ 1 := fun h => hwne (by linear_combination h)
      have hprod' : (w + 1) * riemannZeta (w + 1) ≠ 0 := by
        intro h; apply hprod; linear_combination w * h
      have hdiff : DifferentiableAt ℂ (fun u : ℂ => ((u + 1) * riemannZeta (u + 1))⁻¹) w := by
        refine DifferentiableAt.inv ?_ hprod'
        exact ((differentiableAt_id.add_const 1).mul
          ((differentiableAt_riemannZeta hw1ne).comp w (differentiableAt_id.add_const 1)))
      refine hdiff.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne.mem_nhds hwne] with u hu
      exact Function.update_of_ne hu _ _
    · rw [invZetaShift, continuousAt_update_same]
      have h1 : Tendsto (fun w : ℂ => w + 1) (𝓝[≠] 0) (𝓝 (0 + 1)) :=
        (continuous_id.add continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      rw [zero_add] at h1
      have h2 : Tendsto (fun w : ℂ => w + 1) (𝓝[≠] 0) (𝓝[≠] 1) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1 ?_
        filter_upwards [self_mem_nhdsWithin] with w hw
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hw ⊢
        intro h; apply hw; linear_combination h
      have h3 : Tendsto (fun w : ℂ => w * riemannZeta (w + 1)) (𝓝[≠] 0) (𝓝 1) := by
        refine (riemannZeta_residue_one.comp h2).congr fun w => ?_
        simp only [Function.comp_apply, add_sub_cancel_right]
      have hden : Tendsto (fun w : ℂ => ((w + 1) * (w * riemannZeta (w + 1)))⁻¹) (𝓝[≠] 0) (𝓝 1) := by
        simpa using (h1.mul h3).inv₀ (by norm_num)
      have hid : Tendsto (fun w : ℂ => w) (𝓝[≠] 0) (𝓝 0) :=
        continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hmul : Tendsto (fun w : ℂ => w * ((w + 1) * (w * riemannZeta (w + 1)))⁻¹) (𝓝[≠] 0) (𝓝 0) := by
        simpa using hid.mul hden
      refine hmul.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      have hw' : w ≠ 0 := hw
      field_simp [hw']
  · have hz1 : z + 1 ≠ 1 := fun h => hz0 (by linear_combination h)
    have hre1 : 1 ≤ (z + 1).re := by simp [hz]
    have hzeta_ne : riemannZeta (z + 1) ≠ 0 := riemannZeta_ne_zero_of_one_le_re hre1
    have hz1_ne : z + 1 ≠ 0 := Complex.ne_zero_of_re_pos (by linarith)
    have hzeta_ana : AnalyticAt ℂ riemannZeta (z + 1) :=
      analyticOn_riemannZeta (z + 1) hz1
    have hadd_ana : AnalyticAt ℂ (fun w : ℂ => w + 1) z :=
      analyticAt_id.add analyticAt_const
    have hcomp_ana : AnalyticAt ℂ (fun w : ℂ => riemannZeta (w + 1)) z :=
      AnalyticAt.comp (f := fun w : ℂ => w + 1) (g := riemannZeta) hzeta_ana hadd_ana
    have hbase : AnalyticAt ℂ (fun w : ℂ => ((w + 1) * riemannZeta (w + 1))⁻¹) z :=
      (hadd_ana.mul hcomp_ana).inv (mul_ne_zero hz1_ne hzeta_ne)
    refine hbase.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hz0] with w hw
    simp [invZetaShift, Function.update_of_ne hw]

lemma invZetaShift_eq_laplace {z : ℂ} (hz : 0 < z.re) :
    invZetaShift z = ∫ t in Set.Ioi (0 : ℝ), mertensFun t * Complex.exp (-z * t) := by
  have hz0 : z ≠ 0 := Complex.ne_zero_of_re_pos hz
  have hs : 1 < (z + 1).re := by simp [hz]
  have hs0 : z + 1 ≠ 0 := Complex.ne_zero_of_re_pos (by linarith)
  have hmul := LSeries_one_mul_Lseries_moebius hs
  rw [LSeries_one_eq_riemannZeta hs] at hmul
  have hL_eq : LSeries (fun n => (μ n : ℂ)) (z + 1) = (riemannZeta (z + 1))⁻¹ :=
    eq_inv_of_mul_eq_one_right hmul
  have hsum : LSeriesSummable (fun n => (μ n : ℂ)) (z + 1) :=
    ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (μ k : ℂ)) =O[atTop] fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)
    have hcast : (∑ k ∈ Finset.Icc 1 n, (μ k : ℂ)) = ((mertens n : ℝ) : ℂ) := by
      dsimp only [mertens]; push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, Real.rpow_one, one_mul,
      Real.norm_of_nonneg (Nat.cast_nonneg n)]
    exact mertens_abs_le n
  have hint := LSeries_eq_mul_integral (fun n => (μ n : ℂ)) zero_le_one hs hsum hO
  rw [hL_eq] at hint
  have hinv_eq : invZetaShift z =
      ∫ u in Set.Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊u⌋₊, (μ k : ℂ)) * (u : ℂ) ^ (-((z + 1) + 1)) := by
    rw [invZetaShift, Function.update_of_ne hz0]
    have h1 := congr_arg (fun w => (z + 1)⁻¹ * w) hint
    simp only [← mul_assoc, inv_mul_cancel₀ hs0, one_mul] at h1
    rw [← h1, mul_inv_rev, mul_comm]
  rw [hinv_eq]
  have hchg := (MeasureTheory.integral_comp_exp_Ioi
    (fun u : ℝ => (∑ k ∈ Finset.Icc 1 ⌊u⌋₊, (μ k : ℂ)) * (u : ℂ) ^ (-((z + 1) + 1))) 0).symm
  rw [Real.exp_zero] at hchg
  rw [hchg]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  have hsum_cast : (∑ k ∈ Finset.Icc 1 ⌊Real.exp t⌋₊, (μ k : ℂ)) = ((mertens ⌊Real.exp t⌋₊ : ℝ) : ℂ) := by
    dsimp only [mertens]; push_cast; rfl
  have hexp_pos : 0 < Real.exp t := Real.exp_pos t
  have hcpow : ((Real.exp t : ℝ) : ℂ) ^ (-((z + 1) + 1)) =
      Complex.exp (-z * t) * Complex.exp (-2 * (t : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hexp_pos.ne'),
      ← Complex.ofReal_log hexp_pos.le, Real.log_exp, ← Complex.exp_add]
    congr 1; ring
  have hsmul : Real.exp t • (((mertens ⌊Real.exp t⌋₊ : ℝ) : ℂ) *
      (Complex.exp (-z * t) * Complex.exp (-2 * (t : ℂ)))) =
      mertensFun t * Complex.exp (-z * t) := by
    rw [Complex.real_smul]
    dsimp only [mertensFun]
    rw [Complex.ofReal_div, Complex.ofReal_exp]
    have hexp_ne : Complex.exp (t : ℂ) ≠ 0 := Complex.exp_ne_zero _
    have h2 : Complex.exp (t : ℂ) * Complex.exp (-2 * (t : ℂ)) = (Complex.exp (t : ℂ))⁻¹ := by
      rw [← Complex.exp_add, ← Complex.exp_neg]
      congr 1; ring
    calc Complex.exp (t : ℂ) * (((mertens ⌊Real.exp t⌋₊ : ℝ) : ℂ) *
          (Complex.exp (-z * t) * Complex.exp (-2 * (t : ℂ))))
        = ((mertens ⌊Real.exp t⌋₊ : ℝ) : ℂ) *
          (Complex.exp (t : ℂ) * Complex.exp (-2 * (t : ℂ))) * Complex.exp (-z * t) := by ring
      _ = ((mertens ⌊Real.exp t⌋₊ : ℝ) : ℂ) / Complex.exp (t : ℂ) * Complex.exp (-z * t) := by
          rw [h2, div_eq_mul_inv]
  rw [hsum_cast, hcpow, hsmul]

lemma tendsto_mertens_integral :
    Tendsto (fun T : ℝ => ∫ t : ℝ in (0 : ℝ)..T, mertens ⌊Real.exp t⌋₊ / Real.exp t)
      atTop (𝓝 (invZetaShift 0).re) := by
  have hf_meas : AEStronglyMeasurable mertensFun (volume.restrict (Set.Ioi 0)) := by
    refine Measurable.aestronglyMeasurable ?_
    show Measurable (fun t : ℝ => ((mertens ⌊Real.exp t⌋₊ / Real.exp t : ℝ) : ℂ))
    have h1 : Measurable (fun t : ℝ => ⌊Real.exp t⌋₊) := Real.measurable_exp.nat_floor
    have h2 : Measurable (fun t : ℝ => mertens ⌊Real.exp t⌋₊) :=
      (measurable_of_countable mertens).comp h1
    exact Complex.measurable_ofReal.comp (h2.div Real.measurable_exp)
  have hf_bound : ∀ t ∈ Set.Ioi (0 : ℝ), ‖mertensFun t‖ ≤ 1 := by
    intro t _
    dsimp only [mertensFun]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (Real.exp_pos t)]
    rw [div_le_one (Real.exp_pos t)]
    exact (mertens_abs_le _).trans (Nat.floor_le (Real.exp_pos t).le)
  have hnewman := newman_tauberian zero_le_one hf_meas hf_bound
    (fun z hz => analyticAt_invZetaShift hz) (fun z hz => invZetaShift_eq_laplace hz)
  have hre := (Complex.continuous_re.tendsto _).comp hnewman
  refine hre.congr fun T => ?_
  dsimp only [Function.comp_apply, mertensFun]
  rw [intervalIntegral.integral_ofReal, Complex.ofReal_re]

lemma tendsto_mertens_div :
    Tendsto (fun n : ℕ => mertens n / n) atTop (𝓝 0) := by
  have hint_conv := tendsto_mertens_integral
  let I : ℝ → ℝ := fun T => ∫ t : ℝ in (0 : ℝ)..T, mertens ⌊Real.exp t⌋₊ / Real.exp t
  have hmeas_real : Measurable (fun t : ℝ => mertens ⌊Real.exp t⌋₊ / Real.exp t) :=
    ((measurable_of_countable mertens).comp Real.measurable_exp.nat_floor).div Real.measurable_exp
  have hint_sub : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      I b - I a = ∫ t : ℝ in a..b, mertens ⌊Real.exp t⌋₊ / Real.exp t := by
    intro a b ha hab
    have hint_on : ∀ u v : ℝ, u ≤ v →
        IntervalIntegrable (fun t : ℝ => mertens ⌊Real.exp t⌋₊ / Real.exp t) volume u v := by
      intro u v huv
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huv]
      refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
        hmeas_real.aestronglyMeasurable ?_
      filter_upwards with t
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.exp_pos t), div_le_one (Real.exp_pos t)]
      exact (mertens_abs_le _).trans (Nat.floor_le (Real.exp_pos t).le)
    have := intervalIntegral.integral_add_adjacent_intervals (hint_on 0 a ha) (hint_on a b hab)
    dsimp only [I]
    linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  let ε' : ℝ := min ε 1
  have hε' : 0 < ε' := lt_min hε zero_lt_one
  have hε'_le1 : ε' ≤ 1 := min_le_right _ _
  have hε'_le : ε' ≤ ε := min_le_left _ _
  let Δ : ℝ := Real.log (1 + ε' / 2)
  have hΔ : 0 < Δ := Real.log_pos (by linarith)
  let η : ℝ := (ε' / 4) * Δ
  have hη : 0 < η := by positivity
  obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.mp hint_conv) (η / 2) (half_pos hη)
  have hcauchy : ∀ T₁ T₂ : ℝ, max 0 T₀ ≤ T₁ → max 0 T₀ ≤ T₂ → |I T₂ - I T₁| < η := by
    intro T₁ T₂ h1 h2
    have d1 := hT₀ T₁ (le_trans (le_max_right _ _) h1)
    have d2 := hT₀ T₂ (le_trans (le_max_right _ _) h2)
    rw [Real.dist_eq] at d1 d2
    have htri := abs_sub_le (I T₂) (invZetaShift 0).re (I T₁)
    rw [abs_sub_comm (invZetaShift 0).re (I T₁)] at htri
    linarith
  refine ⟨max 1 (Nat.ceil (Real.exp (max 0 T₀))), fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hT1_ge : max 0 T₀ ≤ Real.log n := by
    have hceil : Real.exp (max 0 T₀) ≤ (n : ℝ) := by
      calc Real.exp (max 0 T₀) ≤ (Nat.ceil (Real.exp (max 0 T₀)) : ℝ) := Nat.le_ceil _
        _ ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hn
    rw [← Real.log_exp (max 0 T₀)]
    exact Real.log_le_log (Real.exp_pos _) hceil
  let T₁ : ℝ := Real.log n
  let T₂ : ℝ := T₁ + Δ
  have hT1_nonneg : 0 ≤ T₁ := le_trans (le_max_left _ _) hT1_ge
  have hT1_le_T2 : T₁ ≤ T₂ := by linarith
  have hdiff_lt : |I T₂ - I T₁| < η := hcauchy T₁ T₂ hT1_ge (le_trans hT1_ge hT1_le_T2)
  rw [hint_sub T₁ T₂ hT1_nonneg hT1_le_T2] at hdiff_lt
  have hstep : ∀ t ∈ Set.Icc T₁ T₂,
      |mertens ⌊Real.exp t⌋₊ - mertens n| ≤ (ε' / 2) * n ∧ Real.exp t ≤ 2 * n := by
    intro t ht
    have hexp_ge : (n : ℝ) ≤ Real.exp t := by
      calc (n : ℝ) = Real.exp T₁ := (Real.exp_log hnpos).symm
        _ ≤ Real.exp t := Real.exp_le_exp.mpr ht.1
    have hexp_le : Real.exp t ≤ (1 + ε' / 2) * n := by
      calc Real.exp t ≤ Real.exp T₂ := Real.exp_le_exp.mpr ht.2
        _ = Real.exp (Real.log n) * Real.exp (Real.log (1 + ε' / 2)) := Real.exp_add _ _
        _ = (n : ℝ) * (1 + ε' / 2) := by
            rw [Real.exp_log hnpos, Real.exp_log (by linarith)]
        _ = (1 + ε' / 2) * n := by ring
    have hn_le_floor : n ≤ ⌊Real.exp t⌋₊ := Nat.le_floor hexp_ge
    have hfloor_le : (⌊Real.exp t⌋₊ : ℝ) ≤ (1 + ε' / 2) * n :=
      (Nat.floor_le (Real.exp_pos t).le).trans hexp_le
    refine ⟨?_, by nlinarith⟩
    calc |mertens ⌊Real.exp t⌋₊ - mertens n|
        ≤ (⌊Real.exp t⌋₊ : ℝ) - n := mertens_sub_abs_le hn_le_floor
      _ ≤ (ε' / 2) * n := by linarith
  have hint_integrable : IntervalIntegrable (fun t : ℝ => mertens ⌊Real.exp t⌋₊ / Real.exp t)
      volume T₁ T₂ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT1_le_T2]
    refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono'
      hmeas_real.aestronglyMeasurable ?_
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.exp_pos t), div_le_one (Real.exp_pos t)]
    exact (mertens_abs_le _).trans (Nat.floor_le (Real.exp_pos t).le)
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hnpos, div_lt_iff₀ hnpos]
  by_contra hge
  push Not at hge
  have hge' : ε' * n ≤ |mertens n| := le_trans (mul_le_mul_of_nonneg_right hε'_le hnpos.le) hge
  rcases le_or_gt 0 (mertens n) with hposM | hnegM
  · rw [abs_of_nonneg hposM] at hge'
    have hlow : η ≤ ∫ t : ℝ in T₁..T₂, mertens ⌊Real.exp t⌋₊ / Real.exp t := by
      have hconst : ∫ _t : ℝ in T₁..T₂, (ε' / 4 : ℝ) = η := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        dsimp only [T₂, η]; ring
      rw [← hconst]
      refine intervalIntegral.integral_mono_on hT1_le_T2 intervalIntegrable_const hint_integrable
        fun t ht => ?_
      have hs := hstep t ht
      have hMlow : (ε' / 2) * n ≤ mertens ⌊Real.exp t⌋₊ := by
        have := (abs_le.mp hs.1).1; linarith
      rw [div_le_div_iff₀ (by norm_num) (Real.exp_pos t)]
      nlinarith [hs.2]
    have hlt := (abs_lt.mp hdiff_lt).2
    linarith
  · rw [abs_of_neg hnegM] at hge'
    have hhigh : ∫ t : ℝ in T₁..T₂, mertens ⌊Real.exp t⌋₊ / Real.exp t ≤ -η := by
      have hconst : ∫ _t : ℝ in T₁..T₂, -(ε' / 4 : ℝ) = -η := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        dsimp only [T₂, η]; ring
      rw [← hconst]
      refine intervalIntegral.integral_mono_on hT1_le_T2 hint_integrable intervalIntegrable_const
        fun t ht => ?_
      have hs := hstep t ht
      have hMhigh : mertens ⌊Real.exp t⌋₊ ≤ -((ε' / 2) * n) := by
        have := (abs_le.mp hs.1).2; linarith
      rw [div_le_iff₀ (Real.exp_pos t)]
      nlinarith [hs.2]
    have hlt := (abs_lt.mp hdiff_lt).1
    linarith

/-! ### Section 4: Combine sum and difference to conclude both densities -/

lemma tendsto_c1_sub_c2_div :
    Tendsto (fun N : ℕ => ((c1 N : ℝ) - (c2 N : ℝ)) / N) atTop (𝓝 0) := by
  have hbound : ∀ X : ℕ, |mertens X| ≤ 1 * X := fun X => by
    rw [one_mul]; exact mertens_abs_le X
  have h := tendsto_cube_weighted_sum zero_le_one hbound tendsto_mertens_div
  rw [zero_mul] at h
  refine h.congr fun N => ?_
  rw [c1_sub_c2 N]

lemma main_proof_1 :
    Tendsto (fun N : ℕ => (c1 N : ℝ) / N) atTop (𝓝 (3 * zeta3 / Real.pi ^ 2)) := by
  have h := (tendsto_c1_add_c2_div.add tendsto_c1_sub_c2_div).div_const 2
  have hlim : (6 * zeta3 / Real.pi ^ 2 + 0) / 2 = 3 * zeta3 / Real.pi ^ 2 := by ring
  rw [hlim] at h
  refine h.congr fun N => ?_
  ring

end OMA.A211337Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a211337.main :=
  OMA.A211337Proof.main_proof_1
