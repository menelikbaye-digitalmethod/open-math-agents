import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R5
import Mathlib
-- Own proof (port-s34): scalar base at the native dimension with comparable sides, by tiling with a box of distinct primes.
-- The Bertrand prime chain (nextP, pseq) follows leaf-s10's s38/l2/primes.lean (our own work).

namespace OMA.L1
open Finset Real
open scoped BigOperators

/-- the integer box with sides `N` -/
noncomputable def bx {n : ℕ} (N : Fin n → ℕ) : Finset (Fin n → ℤ) := Fintype.piFinset fun i => Ico (0 : ℤ) (N i)

lemma mem_bx {n : ℕ} {N : Fin n → ℕ} {x : Fin n → ℤ} : x ∈ bx N ↔ ∀ i, 0 ≤ x i ∧ x i < N i := by
  simp [bx, Fintype.mem_piFinset]

lemma card_bx {n : ℕ} (N : Fin n → ℕ) : (bx N).card = ∏ i, N i := by
  simp [bx, Fintype.card_piFinset]

/-- the part of the box where coordinate `i` is at least `c` -/
lemma card_slab {n : ℕ} (N : Fin n → ℕ) (i : Fin n) (c : ℕ) (hc : c ≤ N i) :
    ((bx N).filter fun x => (c : ℤ) ≤ x i).card = (N i - c) * ∏ j ∈ univ.erase i, N j := by
  classical
  have e : (bx N).filter (fun x => (c : ℤ) ≤ x i) =
      Fintype.piFinset (fun j => if j = i then Ico (c : ℤ) (N i) else Ico (0 : ℤ) (N j)) := by
    ext x
    simp only [mem_filter, mem_bx, Fintype.mem_piFinset]
    constructor
    · rintro ⟨h1, h2⟩ j
      by_cases hj : j = i
      · subst hj; simp only [if_true, mem_Ico]; exact ⟨h2, (h1 j).2⟩
      · simp only [if_neg hj, mem_Ico]; exact h1 j
    · intro h
      refine ⟨fun j => ?_, ?_⟩
      · have hj := h j
        by_cases hji : j = i
        · subst hji; simp only [if_true, mem_Ico] at hj; exact ⟨by omega, hj.2⟩
        · simp only [if_neg hji, mem_Ico] at hj; exact hj
      · have hi := h i
        simp only [if_true, mem_Ico] at hi; exact hi.1
  rw [e, Fintype.card_piFinset, ← Finset.mul_prod_erase univ _ (mem_univ i)]
  congr 1
  · simp
  · refine Finset.prod_congr rfl fun j hj => ?_
    rw [if_neg (Finset.ne_of_mem_erase hj)]
    simp

/-- tiling: a box whose mean exceeds `a` by `n ε` contains a translate of the small box with mean at least `a` -/
theorem tile_core {n : ℕ} (N N' : Fin n → ℕ) (hN : ∀ i, 0 < N i) (hN' : ∀ i, 0 < N' i)
    (f : (Fin n → ℤ) → ℝ) (hf : ∀ x ∈ bx N, f x ∈ Set.Icc (0 : ℝ) 1) (a ε : ℝ) (ha : 0 < a)
    (hε : ∀ i, (N' i : ℝ) ≤ ε * N i)
    (hmean : (a + n * ε) * ∏ i, (N i : ℝ) ≤ ∑ x ∈ bx N, f x) :
    ∃ t : Fin n → ℕ, (∀ i, t i + N' i ≤ N i) ∧
      a * ∏ i, (N' i : ℝ) ≤ ∑ z ∈ bx N', f (fun i => (t i : ℤ) + z i) := by
  classical
  set T : Fin n → ℕ := fun i => N i / N' i with hT
  have hTN : ∀ i, T i * N' i ≤ N i := fun i => Nat.div_mul_le_self _ _
  have hTlt : ∀ i, N i < T i * N' i + N' i := fun i => by
    have := Nat.lt_div_mul_add (a := N i) (hN' i); simpa [hT, Nat.add_comm] using this
  set C : Finset (Fin n → ℤ) := bx (fun i => T i * N' i) with hC
  have hCB : C ⊆ bx N := by
    intro x hx
    rw [hC, mem_bx] at hx
    rw [mem_bx]
    intro i
    refine ⟨(hx i).1, lt_of_lt_of_le (hx i).2 ?_⟩
    exact_mod_cast hTN i
  -- (1) the uncovered part
  have hsd : (bx N \ C) ⊆ univ.biUnion fun i => (bx N).filter fun x => ((T i * N' i : ℕ) : ℤ) ≤ x i := by
    intro x hx
    rw [mem_sdiff] at hx
    rw [mem_biUnion]
    by_contra hcon
    push Not at hcon
    apply hx.2
    rw [hC, mem_bx]
    intro i
    refine ⟨(mem_bx.mp hx.1 i).1, ?_⟩
    by_contra hge
    exact hcon i (mem_univ i) (mem_filter.mpr ⟨hx.1, not_lt.mp hge⟩)
  have hcard : ((bx N \ C).card : ℝ) ≤ n * ε * ∏ i, (N i : ℝ) := by
    have h1 : (bx N \ C).card ≤ ∑ i : Fin n, (N i - T i * N' i) * ∏ j ∈ univ.erase i, N j := by
      refine (Finset.card_le_card hsd).trans (Finset.card_biUnion_le.trans ?_)
      exact Finset.sum_le_sum fun i _ => le_of_eq (card_slab N i _ (hTN i))
    have h2 : ∀ i : Fin n, (((N i - T i * N' i) * ∏ j ∈ univ.erase i, N j : ℕ) : ℝ) ≤ ε * ∏ j, (N j : ℝ) := by
      intro i
      have h3 : N i - T i * N' i ≤ N' i := by have := hTlt i; omega
      have h4 : ((N i - T i * N' i : ℕ) : ℝ) ≤ ε * N i := le_trans (by exact_mod_cast h3) (hε i)
      have h5 : (0 : ℝ) ≤ ∏ j ∈ univ.erase i, (N j : ℝ) := Finset.prod_nonneg fun j _ => Nat.cast_nonneg _
      rw [← Finset.mul_prod_erase univ (fun j => (N j : ℝ)) (mem_univ i)]
      push_cast
      calc ((N i - T i * N' i : ℕ) : ℝ) * ∏ j ∈ univ.erase i, (N j : ℝ)
          ≤ ε * N i * ∏ j ∈ univ.erase i, (N j : ℝ) := mul_le_mul_of_nonneg_right h4 h5
        _ = ε * ((N i : ℝ) * ∏ j ∈ univ.erase i, (N j : ℝ)) := by ring
    calc ((bx N \ C).card : ℝ) ≤ ((∑ i : Fin n, (N i - T i * N' i) * ∏ j ∈ univ.erase i, N j : ℕ) : ℝ) := by
          exact_mod_cast h1
      _ = ∑ i : Fin n, (((N i - T i * N' i) * ∏ j ∈ univ.erase i, N j : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ ∑ _i : Fin n, ε * ∏ j, (N j : ℝ) := Finset.sum_le_sum fun i _ => h2 i
      _ = n * ε * ∏ i, (N i : ℝ) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hsplit : ∑ x ∈ bx N, f x = ∑ x ∈ bx N \ C, f x + ∑ x ∈ C, f x := (Finset.sum_sdiff hCB).symm
  have hsd1 : ∑ x ∈ bx N \ C, f x ≤ ((bx N \ C).card : ℝ) := by
    calc ∑ x ∈ bx N \ C, f x ≤ ∑ _x ∈ bx N \ C, (1 : ℝ) :=
          Finset.sum_le_sum fun x hx => (hf x (mem_sdiff.mp hx).1).2
      _ = ((bx N \ C).card : ℝ) := by simp
  have hCsum : a * ∏ i, (N i : ℝ) ≤ ∑ x ∈ C, f x := by
    have : (a + n * ε) * ∏ i, (N i : ℝ) = a * ∏ i, (N i : ℝ) + n * ε * ∏ i, (N i : ℝ) := by ring
    linarith
  -- (2) the covered part as a double sum over tiles
  set J : Finset (Fin n → ℤ) := bx T with hJ
  have hdouble : ∑ x ∈ C, f x = ∑ j ∈ J, ∑ z ∈ bx N', f (fun i => j i * N' i + z i) := by
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_bij' (fun p _ => fun i => p.1 i * N' i + p.2 i)
      (fun x _ => (fun i => x i / N' i, fun i => x i % N' i)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨j, z⟩ hp
      rw [mem_product, hJ, mem_bx, mem_bx] at hp
      rw [hC, mem_bx]
      intro i
      have hj : 0 ≤ j i ∧ j i < (T i : ℤ) := hp.1 i
      have hz : 0 ≤ z i ∧ z i < (N' i : ℤ) := hp.2 i
      have hpos : (0 : ℤ) < N' i := by exact_mod_cast hN' i
      show 0 ≤ j i * N' i + z i ∧ j i * N' i + z i < ((T i * N' i : ℕ) : ℤ)
      refine ⟨add_nonneg (mul_nonneg hj.1 hpos.le) hz.1, ?_⟩
      have : (j i + 1) * (N' i : ℤ) ≤ (T i : ℤ) * N' i := by
        apply mul_le_mul_of_nonneg_right _ hpos.le; omega
      push_cast
      nlinarith
    · intro x hx
      rw [hC, mem_bx] at hx
      rw [mem_product, hJ, mem_bx, mem_bx]
      refine ⟨fun i => ?_, fun i => ?_⟩
      · have hpos : (0 : ℤ) < N' i := by exact_mod_cast hN' i
        refine ⟨Int.ediv_nonneg (hx i).1 hpos.le, ?_⟩
        apply Int.ediv_lt_of_lt_mul hpos
        have := (hx i).2; push_cast at this; exact this
      · have hpos : (0 : ℤ) < N' i := by exact_mod_cast hN' i
        exact ⟨Int.emod_nonneg _ hpos.ne', Int.emod_lt_of_pos _ hpos⟩
    · rintro ⟨j, z⟩ hp
      rw [mem_product, hJ, mem_bx, mem_bx] at hp
      ext i
      · have hpos : (0 : ℤ) < N' i := by exact_mod_cast hN' i
        have hz := hp.2 i
        show (j i * N' i + z i) / N' i = j i
        rw [add_comm, Int.add_mul_ediv_right _ _ hpos.ne', Int.ediv_eq_zero_of_lt hz.1 hz.2, zero_add]
      · have hpos : (0 : ℤ) < N' i := by exact_mod_cast hN' i
        have hz := hp.2 i
        show (j i * N' i + z i) % N' i = z i
        rw [add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hz.1 hz.2]
    · intro x _
      funext i
      show x i / N' i * N' i + x i % N' i = x i
      exact Int.ediv_mul_add_emod (x i) (N' i)
    · rintro ⟨j, z⟩ _
      rfl
  -- (3) pigeonhole
  by_contra hcon
  push Not at hcon
  have hall : ∀ j ∈ J, ∑ z ∈ bx N', f (fun i => j i * N' i + z i) ≤ a * ∏ i, (N' i : ℝ) := by
    intro j hj
    rw [hJ, mem_bx] at hj
    have hnat : ∀ i, ((j i).toNat : ℤ) = j i := fun i => Int.toNat_of_nonneg (hj i).1
    have h := hcon (fun i => (j i).toNat * N' i) (fun i => by
      have h1 : (j i).toNat < T i := by have := (hj i).2; have := hnat i; omega
      calc (j i).toNat * N' i + N' i = ((j i).toNat + 1) * N' i := by ring
        _ ≤ T i * N' i := Nat.mul_le_mul_right _ h1
        _ ≤ N i := hTN i)
    refine le_of_lt (lt_of_le_of_lt (le_of_eq ?_) h)
    refine Finset.sum_congr rfl fun z _ => ?_
    congr 1
    funext i
    push_cast
    rw [hnat i]
  have hJcard : (J.card : ℝ) * ∏ i, (N' i : ℝ) ≤ ∏ i, (N i : ℝ) := by
    rw [hJ, card_bx]
    push_cast
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod (fun i _ => by positivity) fun i _ => by exact_mod_cast hTN i
  have hle : ∑ x ∈ C, f x ≤ (J.card : ℝ) * (a * ∏ i, (N' i : ℝ)) := by
    rw [hdouble, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hall
  have hNprod : (0 : ℝ) < ∏ i, (N i : ℝ) := Finset.prod_pos fun i _ => by exact_mod_cast hN i
  by_cases hJe : J = ∅
  · rw [hJe] at hle
    simp at hle
    nlinarith
  · obtain ⟨j0, hj0⟩ := Finset.nonempty_iff_ne_empty.mpr hJe
    -- strict inequality at one tile gives a strict total
    have hlt : ∑ j ∈ J, ∑ z ∈ bx N', f (fun i => j i * N' i + z i) < ∑ _j ∈ J, a * ∏ i, (N' i : ℝ) := by
      refine Finset.sum_lt_sum hall ⟨j0, hj0, ?_⟩
      have hj := hj0
      rw [hJ, mem_bx] at hj
      have hnat : ∀ i, ((j0 i).toNat : ℤ) = j0 i := fun i => Int.toNat_of_nonneg (hj i).1
      have h := hcon (fun i => (j0 i).toNat * N' i) (fun i => by
        have h1 : (j0 i).toNat < T i := by have := (hj i).2; have := hnat i; omega
        calc (j0 i).toNat * N' i + N' i = ((j0 i).toNat + 1) * N' i := by ring
          _ ≤ T i * N' i := Nat.mul_le_mul_right _ h1
          _ ≤ N i := hTN i)
      refine lt_of_le_of_lt (le_of_eq ?_) h
      refine Finset.sum_congr rfl fun z _ => ?_
      congr 1
      funext i
      push_cast
      rw [hnat i]
    rw [Finset.sum_const, nsmul_eq_mul, ← hdouble] at hlt
    have : (J.card : ℝ) * (a * ∏ i, (N' i : ℝ)) ≤ a * ∏ i, (N i : ℝ) := by
      calc (J.card : ℝ) * (a * ∏ i, (N' i : ℝ)) = a * ((J.card : ℝ) * ∏ i, (N' i : ℝ)) := by ring
        _ ≤ a * ∏ i, (N i : ℝ) := mul_le_mul_of_nonneg_left hJcard ha.le
    linarith

end OMA.L1

namespace OMA.L1
open Finset Real MvPolynomial
open scoped BigOperators NNReal

/-- next prime in (m, 2m] (leaf-s10, s38/l2/primes.lean) -/
noncomputable def nextP (m : ℕ) : ℕ := if h : m ≠ 0 then Classical.choose (Nat.exists_prime_lt_and_le_two_mul m h) else 2

theorem nextP_spec (m : ℕ) (h : m ≠ 0) : (nextP m).Prime ∧ m < nextP m ∧ nextP m ≤ 2 * m := by
  unfold nextP
  rw [dif_pos h]
  exact Classical.choose_spec (Nat.exists_prime_lt_and_le_two_mul m h)

noncomputable def pseq (m : ℕ) : ℕ → ℕ
  | 0 => nextP m
  | (i + 1) => nextP (pseq m i)

theorem pseq_facts (m : ℕ) (hm : m ≠ 0) :
    ∀ i, (pseq m i).Prime ∧ m < pseq m i ∧ pseq m i ≤ 2 ^ (i + 1) * m
  | 0 => by
    obtain ⟨h1, h2, h3⟩ := nextP_spec m hm
    exact ⟨h1, h2, by simpa [pseq] using h3⟩
  | (i + 1) => by
    obtain ⟨h1, h2, h3⟩ := pseq_facts m hm i
    obtain ⟨g1, g2, g3⟩ := nextP_spec (pseq m i) (by omega)
    refine ⟨g1, by simp only [pseq]; omega, ?_⟩
    simp only [pseq]
    calc nextP (pseq m i) ≤ 2 * pseq m i := g3
      _ ≤ 2 * (2 ^ (i + 1) * m) := Nat.mul_le_mul_left 2 h3
      _ = 2 ^ (i + 1 + 1) * m := by ring

theorem pseq_lt (m : ℕ) (hm : m ≠ 0) (i : ℕ) : pseq m i < pseq m (i + 1) := by
  obtain ⟨-, h2, -⟩ := pseq_facts m hm i
  exact (nextP_spec (pseq m i) (by omega)).2.1

/-- a box of `n` distinct comparable primes of size about `U` -/
theorem ptb (n : ℕ) (U q : ℝ) (hq : 1 ≤ q) (hU : 2 ^ (n + 1) * q ≤ U) :
    ∃ N' : Fin n → ℕ, (∀ i, (N' i).Prime) ∧ Function.Injective N' ∧ (∀ i j, N' i ≤ 2 ^ (n + 1) * N' j) ∧
      (∀ i, q ≤ N' i) ∧ (∀ i, (N' i : ℝ) ≤ U) ∧ ∀ i, U ≤ 2 ^ (n + 1) * (N' i : ℝ) := by
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hUq : 2 * q ≤ U / 2 ^ n := by
    rw [le_div_iff₀ h2n]
    calc 2 * q * 2 ^ n = 2 ^ (n + 1) * q := by ring
      _ ≤ U := hU
  set m : ℕ := ⌊U / 2 ^ n⌋₊ with hm
  have hm1 : (m : ℝ) ≤ U / 2 ^ n := Nat.floor_le (by linarith)
  have hm2 : U / 2 ^ n < m + 1 := Nat.lt_floor_add_one _
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0] at hm2
    norm_num at hm2
    linarith
  have hmono : StrictMono (pseq m) := strictMono_nat_of_lt_succ (pseq_lt m hm0)
  refine ⟨fun i => pseq m i, fun i => (pseq_facts m hm0 i).1,
    fun i j hij => Fin.ext (hmono.injective hij), fun i j => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · obtain ⟨-, -, h3⟩ := pseq_facts m hm0 i
    obtain ⟨-, g2, -⟩ := pseq_facts m hm0 j
    have hi : (i : ℕ) + 1 ≤ n := i.isLt
    calc pseq m i ≤ 2 ^ ((i : ℕ) + 1) * m := h3
      _ ≤ 2 ^ n * m := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi)
      _ ≤ 2 ^ n * pseq m j := Nat.mul_le_mul_left _ g2.le
      _ ≤ 2 ^ (n + 1) * pseq m j := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
  · obtain ⟨-, g2, -⟩ := pseq_facts m hm0 i
    have : (m : ℝ) + 1 ≤ pseq m i := by exact_mod_cast g2
    linarith
  · obtain ⟨-, -, h3⟩ := pseq_facts m hm0 i
    have hi : (i : ℕ) + 1 ≤ n := i.isLt
    have h4 : pseq m i ≤ 2 ^ n * m :=
      h3.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi))
    have h5 : (pseq m i : ℝ) ≤ 2 ^ n * m := by exact_mod_cast h4
    have h6 : (2 : ℝ) ^ n * m ≤ U := by
      have := mul_le_mul_of_nonneg_left hm1 h2n.le
      rwa [mul_div_cancel₀ _ h2n.ne'] at this
    linarith
  · obtain ⟨-, g2, -⟩ := pseq_facts m hm0 i
    have h7 : (m : ℝ) + 1 ≤ pseq m i := by exact_mod_cast g2
    have h8 : U < 2 ^ n * ((m : ℝ) + 1) := by
      rw [div_lt_iff₀ h2n] at hm2
      linarith
    have h9 : (2 : ℝ) ^ n * ((m : ℝ) + 1) ≤ 2 ^ n * (pseq m i : ℝ) := mul_le_mul_of_nonneg_left h7 h2n.le
    have h10 : (2 : ℝ) ^ n * (pseq m i : ℝ) ≤ 2 ^ (n + 1) * (pseq m i : ℝ) := by
      rw [pow_succ]; nlinarith [Nat.cast_nonneg (α := ℝ) (pseq m i)]
    linarith

/-- the cost exponent absorbs the constants -/
theorem cost_abs (n : ℕ) (p : ℝ) (hp : 2 ≤ p) :
    (n : ℝ) * 2 ^ (3 * n + 4) * Real.exp (4 * p) ≤ Real.exp ((p + 2) ^ (2 * n + 4)) := by
  have h1 : (n : ℝ) ≤ Real.exp n := by have := Real.add_one_le_exp (n : ℝ); linarith
  have h2 : (2 : ℝ) ^ (3 * n + 4) ≤ Real.exp ((3 * n + 4 : ℕ) : ℝ) := by
    rw [← Real.exp_one_rpow, Real.rpow_natCast]
    exact pow_le_pow_left₀ (by norm_num) (by have := Real.add_one_le_exp (1 : ℝ); linarith) _
  have h3 : (n : ℝ) * 2 ^ (3 * n + 4) * Real.exp (4 * p) ≤
      Real.exp ((n : ℝ) + ((3 * n + 4 : ℕ) : ℝ) + 4 * p) := by
    rw [Real.exp_add, Real.exp_add]
    have := Real.exp_pos (4 * p)
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h20 : (0 : ℝ) ≤ 2 ^ (3 * n + 4) := by positivity
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul h1 h2 h20 (Real.exp_pos _).le) this.le
  refine h3.trans (Real.exp_le_exp.mpr ?_)
  have hE : ((2 * n + 4 : ℕ) : ℝ) ≤ (p + 2) ^ (2 * n + 3) := by
    have ha : (2 * n + 4 : ℕ) ≤ 2 ^ (2 * n + 3) := by
      have := Nat.lt_two_pow_self (n := 2 * n + 3)
      omega
    calc ((2 * n + 4 : ℕ) : ℝ) ≤ ((2 ^ (2 * n + 3) : ℕ) : ℝ) := by exact_mod_cast ha
      _ = (2 : ℝ) ^ (2 * n + 3) := by push_cast; rfl
      _ ≤ (p + 2) ^ (2 * n + 3) := pow_le_pow_left₀ (by norm_num) (by linarith) _
  have hpow : (p + 2) ^ (2 * n + 4) = (p + 2) ^ (2 * n + 3) * (p + 2) := by rw [pow_succ]
  rw [hpow]
  push_cast at hE ⊢
  nlinarith

end OMA.L1

namespace OMA.L1
open Finset Real MvPolynomial
open scoped BigOperators NNReal

/-- the patch value, the admissibility of the patch, of the function, and the conclusion, as in the reduction -/
noncomputable def Vv (m d : ℕ) (P : (i : Fin d) → MvPolynomial (Fin m ⊕ Fin i) ℝ) (φ : (Fin d → ℝ) → ℝ)
    (t : Fin m → ℝ) : ℝ :=
  ∑' b : Fin d → ℤ, φ fun i => b i - aeval (Sum.elim t fun j => (b (j.castLE i.2.le) : ℝ)) (P i)

def Gg (k m d : ℕ) (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Fin m ⊕ Fin i) ℝ)
    (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0) : Prop :=
  (∀ i, 1 ≤ w i ∧ w i ≤ k - 2) ∧ Monotone w ∧
    (∀ i, P i ∈ restrictSupport ℝ {m | m.weight (Sum.elim 1 fun j => w (j.castLE i.2.le)) ≤ w i}) ∧
    (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x, φ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) ∧ LipschitzWith L φ

def Ff (k m : ℕ) (N : Fin m → ℕ) (f : (Fin m → ℤ) → ℝ) : Prop :=
  (∀ x ∈ Fintype.piFinset fun i => Ico (0 : ℤ) (N i), f x ∈ Set.Icc (0 : ℝ) 1) ∧
    ∀ u v : Fin m → ℤ, v ≠ 0 → ∃ j < k, (∃ i, ¬ (0 ≤ u i + j * v i ∧ u i + j * v i < N i)) ∨ f (u + (j : ℤ) • v) = 0

def Ss (k m : ℕ) (N : Fin m → ℕ) (f : (Fin m → ℤ) → ℝ) (Λ : ℝ) (D : ℕ) (c : ℝ) : Prop :=
  ∃ q > 0, ∃ (u l : Fin m → ℕ) (d : ℕ) (w : Fin d → ℕ) (P : (i : Fin d) → MvPolynomial (Fin m ⊕ Fin i) ℝ)
    (φ : (Fin d → ℝ) → ℝ) (L : ℝ≥0),
    (∀ i j, j < l i → u i + q * j < N i) ∧ (∀ i, exp (-c) * N i ≤ l i) ∧ Gg k m d w P φ L ∧ d ≤ D ∧
    d + log (1 + L) ≤ c ∧ exp (-c) ≤ 𝔼 x : (i : Fin m) → Fin (l i),
      (f (fun i => ((u i + q * (x i : ℕ) : ℕ) : ℤ)) - Λ) * Vv m d P φ fun i => ((x i : ℕ) : ℝ)

theorem h3_core (k n : ℕ) (hn : 0 < n) (p a Λ Λ' : ℝ) (D : ℕ) (hp : 2 ≤ p) (ha : exp (-p) ≤ a)
    (hΛ' : Λ' ≤ Λ)
    (horacle : ∀ N' : Fin n → ℕ, (∀ i, (N' i).Prime) → N'.Injective → (∀ i j, N' i ≤ 2 ^ (n + 1) * N' j) →
      (∀ i, exp p ≤ N' i) → ∀ f', Ff k n N' f' →
      a ≤ 𝔼 x ∈ Fintype.piFinset (fun i => Ico (0 : ℤ) (N' i)), f' x → Ss k n N' f' Λ D p)
    (N : Fin n → ℕ) (hNbig : ∀ i, exp ((p + 2) ^ (2 * n + 4)) ≤ N i)
    (hNcomp : ∀ i j, (N i : ℝ) ≤ 2 ^ (n + 1) * exp p * N j)
    (f : (Fin n → ℤ) → ℝ) (hF : Ff k n N f) (c0 : ℝ) (hc0 : 0 ≤ c0 ∧ c0 ≤ 1)
    (hcorr : exp (-p) ≤ 𝔼 x ∈ Fintype.piFinset (fun i => Ico (0 : ℤ) (N i)), (f x - a) * c0) :
    Ss k n N f Λ' D ((p + 2) ^ (2 * n + 4)) := by
  obtain ⟨hf1, hf2⟩ := hF
  set c : ℝ := (p + 2) ^ (2 * n + 4) with hc
  have hA : (0 : ℝ) < exp p := exp_pos p
  have hem : exp (-p) * exp p = 1 := by rw [← exp_add]; simp
  have hNposR : ∀ i, (0 : ℝ) < N i := fun i => lt_of_lt_of_le (exp_pos _) (hNbig i)
  have hNpos : ∀ i, 0 < N i := fun i => by exact_mod_cast hNposR i
  have hprod : (0 : ℝ) < ∏ i, (N i : ℝ) := Finset.prod_pos fun i _ => hNposR i
  have hcard : ((bx N).card : ℝ) = ∏ i, (N i : ℝ) := by rw [card_bx]; push_cast; rfl
  have hapos : 0 < a := lt_of_lt_of_le (exp_pos _) ha
  -- the mean of f
  have hmean : (a + exp (-p)) * ∏ i, (N i : ℝ) ≤ ∑ x ∈ bx N, f x := by
    have hcorr' : exp (-p) ≤ 𝔼 x ∈ bx N, (f x - a) * c0 := hcorr
    rw [Finset.expect_eq_sum_div_card, hcard, le_div_iff₀ hprod] at hcorr'
    have e : ∑ x ∈ bx N, (f x - a) * c0 = c0 * (∑ x ∈ bx N, f x - a * ∏ i, (N i : ℝ)) := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]; ring
    rw [e] at hcorr'
    have hpos : 0 < exp (-p) * ∏ i, (N i : ℝ) := mul_pos (exp_pos _) hprod
    have hX : 0 ≤ ∑ x ∈ bx N, f x - a * ∏ i, (N i : ℝ) := by
      by_contra hneg
      have : c0 * (∑ x ∈ bx N, f x - a * ∏ i, (N i : ℝ)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hc0.1 (le_of_lt (not_le.mp hneg))
      linarith
    have : c0 * (∑ x ∈ bx N, f x - a * ∏ i, (N i : ℝ)) ≤ ∑ x ∈ bx N, f x - a * ∏ i, (N i : ℝ) :=
      mul_le_of_le_one_left hX hc0.2
    linarith
  -- the prime box
  let i0 : Fin n := ⟨0, hn⟩
  have hK := cost_abs n p hp
  rw [← hc] at hK
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have e2 : exp (2 * p) = exp p * exp p := by rw [← exp_add]; congr 1; ring
  have e4 : exp (4 * p) = exp p * exp p * exp p * exp p := by
    rw [← exp_add, ← exp_add, ← exp_add]; congr 1; ring
  set Dn : ℝ := (n : ℝ) * 2 ^ (n + 2) * (exp p * exp p) with hDn
  have hDnpos : 0 < Dn := by positivity
  set U : ℝ := (N i0 : ℝ) / Dn with hU
  have hUD : U * Dn = N i0 := div_mul_cancel₀ _ hDnpos.ne'
  have h1e : (1 : ℝ) ≤ exp p := by have := Real.add_one_le_exp p; linarith
  have h23 : (2 : ℝ) ^ (3 * n + 4) = 2 ^ (n + 1) * 2 ^ (n + 2) * 2 ^ (n + 1) := by
    rw [← pow_add, ← pow_add]; congr 1; ring
  have hNi0 : (n : ℝ) * 2 ^ (3 * n + 4) * (exp p * exp p * exp p * exp p) ≤ N i0 := by
    rw [← e4]; exact hK.trans (hNbig i0)
  have hUbig : 2 ^ (n + 1) * exp p ≤ U := by
    rw [hU, le_div_iff₀ hDnpos]
    have h2 : (1 : ℝ) ≤ 2 ^ (n + 1) := one_le_pow₀ (by norm_num)
    have : 2 ^ (n + 1) * exp p * Dn ≤ (n : ℝ) * 2 ^ (3 * n + 4) * (exp p * exp p * exp p * exp p) := by
      rw [hDn, h23]
      have hpos : (0 : ℝ) ≤ (n : ℝ) * 2 ^ (n + 1) * 2 ^ (n + 2) * (exp p * exp p * exp p) := by positivity
      have : (1 : ℝ) ≤ 2 ^ (n + 1) * exp p := by nlinarith
      nlinarith
    linarith
  obtain ⟨N', hprime, hinj, hcomp, hlow, hup, hUle⟩ := ptb n U (exp p) h1e hUbig
  have hN'pos : ∀ i, 0 < N' i := fun i => (hprime i).pos
  -- the tiling
  set ε : ℝ := exp (-p) / (2 * n) with hε
  have hεN : ∀ i, (N' i : ℝ) ≤ ε * N i := by
    intro i
    refine (hup i).trans ?_
    -- U ≤ ε N i  ⟸  N i0 ≤ 2^(n+1) exp p N i
    have h1 := hNcomp i0 i
    rw [hU, div_le_iff₀ hDnpos, hε, hDn]
    have : exp (-p) / (2 * n) * N i * ((n : ℝ) * 2 ^ (n + 2) * (exp p * exp p)) =
        2 ^ (n + 1) * (exp (-p) * exp p) * exp p * N i := by
      rw [pow_succ 2 (n + 1)]; field_simp
    rw [this, hem]
    linarith
  have hnε : (n : ℝ) * ε = exp (-p) / 2 := by rw [hε]; field_simp
  have hmean' : (a + n * ε) * ∏ i, (N i : ℝ) ≤ ∑ x ∈ bx N, f x := by
    refine le_trans ?_ hmean
    apply mul_le_mul_of_nonneg_right _ hprod.le
    rw [hnε]; have := exp_pos (-p); linarith
  obtain ⟨t, htN, htile⟩ := tile_core N N' hNpos hN'pos f hf1 a ε hapos hεN hmean'
  -- the function on the tile
  set f' : (Fin n → ℤ) → ℝ := fun z => f (fun i => (t i : ℤ) + z i) with hf'
  have hmem : ∀ z ∈ bx N', (fun i => (t i : ℤ) + z i) ∈ bx N := by
    intro z hz
    rw [mem_bx] at hz ⊢
    intro i
    have := htN i
    have h1 := (hz i).1; have h2 := (hz i).2
    constructor <;> omega
  have hF' : Ff k n N' f' := by
    refine ⟨fun z hz => hf1 _ (hmem z hz), fun u v hv => ?_⟩
    obtain ⟨j, hj, h⟩ := hf2 (fun i => (t i : ℤ) + u i) v hv
    refine ⟨j, hj, ?_⟩
    by_cases hin : ∃ i, ¬ (0 ≤ u i + j * v i ∧ u i + j * v i < N' i)
    · exact Or.inl hin
    · right
      push Not at hin
      rcases h with ⟨i, hi⟩ | h0
      · exfalso
        apply hi
        have := hin i
        have := htN i
        constructor <;> omega
      · rw [hf']
        show f (fun i => (t i : ℤ) + (u + (j : ℤ) • v) i) = 0
        rw [← h0]
        congr 1
        funext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
  have hprod' : (0 : ℝ) < ∏ i, (N' i : ℝ) := Finset.prod_pos fun i _ => by exact_mod_cast hN'pos i
  have hcard' : ((bx N').card : ℝ) = ∏ i, (N' i : ℝ) := by rw [card_bx]; push_cast; rfl
  have hmeanf' : a ≤ 𝔼 x ∈ Fintype.piFinset (fun i => Ico (0 : ℤ) (N' i)), f' x := by
    show a ≤ 𝔼 x ∈ bx N', f' x
    rw [Finset.expect_eq_sum_div_card, hcard', le_div_iff₀ hprod']
    exact htile
  obtain ⟨q, hq, u, l, d, w, P, φ, L, hbox, hlen, hG, hdD, hcostp, hcor⟩ :=
    horacle N' hprime hinj hcomp hlow f' hF' hmeanf'
  have hpc : p ≤ c := by
    have h1 : p + 2 ≤ (p + 2) ^ (2 * n + 4) := le_self_pow₀ (by linarith) (by omega)
    rw [hc]; linarith
  have hVnn : ∀ t' : Fin n → ℝ, 0 ≤ Vv n d P φ t' := fun t' => tsum_nonneg fun b => (hG.2.2.2.1 _).1
  refine ⟨q, hq, fun i => t i + u i, l, d, w, P, φ, L, ?_, ?_, hG, hdD, hcostp.trans hpc, ?_⟩
  · intro i j hj
    have := hbox i j hj
    have := htN i
    show t i + u i + q * j < N i
    omega
  · intro i
    -- exp(-c) N i ≤ exp(-p) N' i ≤ l i
    refine le_trans ?_ (hlen i)
    have hec : exp (-c) * exp c = 1 := by rw [← exp_add]; simp
    have h1 := hNcomp i i0
    have h2 := hUle i
    have h3 : (n : ℝ) * 2 ^ (3 * n + 4) * (exp p * exp p * exp p * exp p) ≤ exp c := by rw [← e4]; exact hK
    -- N i ≤ 2^(n+1) exp p * U * Dn ; U ≤ 2^(n+1) N' i
    have h4 : (N i : ℝ) ≤ 2 ^ (n + 1) * exp p * (2 ^ (n + 1) * (N' i : ℝ) * Dn) := by
      have : (N i0 : ℝ) ≤ 2 ^ (n + 1) * (N' i : ℝ) * Dn := by
        rw [← hUD]; exact mul_le_mul_of_nonneg_right h2 hDnpos.le
      calc (N i : ℝ) ≤ 2 ^ (n + 1) * exp p * N i0 := h1
        _ ≤ 2 ^ (n + 1) * exp p * (2 ^ (n + 1) * (N' i : ℝ) * Dn) :=
            mul_le_mul_of_nonneg_left this (by positivity)
    have h5 : 2 ^ (n + 1) * exp p * (2 ^ (n + 1) * (N' i : ℝ) * Dn) =
        (n : ℝ) * 2 ^ (3 * n + 4) * (exp p * exp p * exp p) * N' i := by
      rw [hDn, h23]; ring
    rw [h5] at h4
    have hN'nn : (0 : ℝ) ≤ N' i := Nat.cast_nonneg _
    have h6 : exp (-c) * (N i : ℝ) ≤ exp (-c) * ((n : ℝ) * 2 ^ (3 * n + 4) * (exp p * exp p * exp p) * N' i) :=
      mul_le_mul_of_nonneg_left h4 (exp_pos _).le
    have h7 : (n : ℝ) * 2 ^ (3 * n + 4) * (exp p * exp p * exp p) * exp p ≤ exp c := by
      calc (n : ℝ) * 2 ^ (3 * n + 4) * (exp p * exp p * exp p) * exp p
          = (n : ℝ) * 2 ^ (3 * n + 4) * (exp p * exp p * exp p * exp p) := by ring
        _ ≤ exp c := h3
    -- multiply h7 by exp(-c) exp(-p) N' i
    have h8 : exp (-c) * ((n : ℝ) * 2 ^ (3 * n + 4) * (exp p * exp p * exp p)) ≤ exp (-p) := by
      have hpos : (0 : ℝ) < exp (-c) * exp (-p) := mul_pos (exp_pos _) (exp_pos _)
      have := mul_le_mul_of_nonneg_left h7 hpos.le
      have e1 : exp (-c) * exp (-p) * ((n : ℝ) * 2 ^ (3 * n + 4) * (exp p * exp p * exp p) * exp p) =
          exp (-c) * ((n : ℝ) * 2 ^ (3 * n + 4) * (exp p * exp p * exp p)) * (exp (-p) * exp p) := by ring
      have e2' : exp (-c) * exp (-p) * exp c = exp (-p) * (exp (-c) * exp c) := by ring
      rw [e1, e2', hem, hec, mul_one, mul_one] at this
      exact this
    calc exp (-c) * (N i : ℝ)
        ≤ exp (-c) * ((n : ℝ) * 2 ^ (3 * n + 4) * (exp p * exp p * exp p) * N' i) := h6
      _ = exp (-c) * ((n : ℝ) * 2 ^ (3 * n + 4) * (exp p * exp p * exp p)) * N' i := by ring
      _ ≤ exp (-p) * N' i := mul_le_mul_of_nonneg_right h8 hN'nn
  · refine le_trans (exp_le_exp.mpr (neg_le_neg hpc)) (le_trans hcor ?_)
    refine Finset.expect_le_expect fun x _ => ?_
    have e : f' (fun i => ((u i + q * (x i : ℕ) : ℕ) : ℤ)) =
        f (fun i => ((t i + u i + q * (x i : ℕ) : ℕ) : ℤ)) := by
      rw [hf']
      show f (fun i => (t i : ℤ) + ((u i + q * (x i : ℕ) : ℕ) : ℤ)) = _
      congr 1
      funext i
      push_cast
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (by linarith) (hVnn _)

end OMA.L1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R5.H3 := by
  intro k hk n τ hτ hτ2
  have hn : 0 < n := Nat.mul_pos (by omega) (by omega)
  refine ⟨2 * n + 4, by omega, ?_⟩
  intro B T V G F S p a Λ D hp ha hΛ hΛ1 horacle N hNbig hNcomp f hF d w P φ L hd hG hcost hcorr
  subst hd
  have hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1 := hG.2.2.2.1
  have hV : ∀ t : Fin n → ℝ, V n 0 P φ t = φ (fun i => i.elim0) := by
    intro t
    show (∑' b : Fin 0 → ℤ, φ fun i => (b i : ℝ) - MvPolynomial.aeval
      (Sum.elim t fun j => (b (j.castLE i.2.le) : ℝ)) (P i)) = _
    rw [tsum_eq_single (fun i => i.elim0) (fun b hb => absurd (Subsingleton.elim b _) hb)]
    congr 1
    exact Subsingleton.elim _ _
  simp only [hV] at hcorr
  have hΛ' : (1 - τ) ^ (k - 1) * Λ ≤ Λ := by
    have h0 : 0 ≤ Λ := le_trans (le_trans (Real.exp_pos _).le ha) hΛ
    have h1 : (1 - τ) ^ (k - 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    exact mul_le_of_le_one_left h0 h1
  exact OMA.L1.h3_core k n hn p a Λ _ D hp ha hΛ' horacle N hNbig hNcomp f hF _ (hφ _) hcorr
