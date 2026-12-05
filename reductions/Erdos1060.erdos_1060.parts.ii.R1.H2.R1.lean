import OMAReductions.R_Erdos1060_erdos_1060_parts_ii_R1
import Mathlib

/-!
# Core decomposition and unitary fibers of the divisor-sum product

For a preimage k, take the full prime powers of k supported on the common
prime divisors of k and σ(k). Removing their product leaves a unitary preimage
of a single smaller target. The first input counts the distinct cores realized.

Inside a unitary fiber the prime exponents are fixed whenever present.
Cancelling common blocks from two distinct solutions leaves coprime a,b
with σ(a)=mb and σ(b)=ma. The product of the differing blocks has abundancy
m². Its log abundancy is a weighted Hamming distance. Within each parity
class the differing blocks form an odd unitary divisor r of the target, and m
divides its complement. When these divisors realize at most one
nontrivial square abundancy, there is at most one nonzero distance, so a
rank bound gives at most ω(n)+1 solutions in each class. The second input
concerns only the exceptional unitary fibers.
-/

namespace OMA.R_Erdos1060_erdos_1060_parts_ii_R1_H2_R1

open Finset ArithmeticFunction Filter
open scoped ArithmeticFunction.sigma BigOperators

theorem self_le_sigma (a : ℕ) (ha : a ≠ 0) : a ≤ σ 1 a := by
  rw [sigma_one_apply]
  exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors.mpr ⟨dvd_refl _, ha⟩)

theorem coprime_collision {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hne : a ≠ b) (he : a * σ 1 a = b * σ 1 b) :
    ∃ m : ℕ, 2 ≤ m ∧ σ 1 a = b*m ∧ σ 1 b = a*m ∧ σ 1 (a*b) = (a*b)*m^2 := by
  have hd : b ∣ a * σ 1 a := he ▸ dvd_mul_right _ _
  obtain ⟨m, hm⟩ := hab.symm.dvd_of_dvd_mul_left hd
  have hm' : σ 1 b = a*m := by
    apply Nat.eq_of_mul_eq_mul_left hb
    rw [← he, hm]
    ring
  refine ⟨m, ?_, hm, hm', ?_⟩
  · have h1 := self_le_sigma a ha.ne'
    have h2 := self_le_sigma b hb.ne'
    by_contra! h
    interval_cases m <;> simp_all
    omega
  · rw [isMultiplicative_sigma.map_mul_of_coprime hab, hm, hm']
    ring

theorem product_rank_bound {X J D : Type*} [Fintype X] [Fintype J] [Fintype D]
    (A : D → X → J → ℝ) (B : D → J → X → ℝ)
    (hdiag : ∀ x, ∏ d, (∑ j, A d x j * B d j x) = 1)
    (hoff : ∀ x y, x ≠ y → ∏ d, (∑ j, A d x j * B d j y) = 0) :
    Fintype.card X ≤ Fintype.card J ^ Fintype.card D := by
  classical
  let M : Matrix X (D → J) ℝ := fun x f => ∏ d, A d x (f d)
  let N : Matrix (D → J) X ℝ := fun f y => ∏ d, B d (f d) y
  have hid : M*N = 1 := by
    ext x y
    rw [Matrix.mul_apply]
    change ∑ f : D → J, (∏ d, A d x (f d)) * (∏ d, B d (f d) y) = _
    simp_rw [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (d : D) (j : J) => A d x j * B d j y)]
    by_cases h : x = y
    · subst y
      simp [hdiag]
    · simp [h, hoff x y h]
  have h := (Matrix.rank_mul_le_left M N).trans M.rank_le_card_width
  simpa [hid, Fintype.card_fun] using h

theorem weighted_distance_bound {X I D : Type*} [Fintype X] [Fintype I] [Fintype D]
    (c : X → I → Bool) (w : I → ℝ) (v : D → ℝ) (hv : ∀ d, v d ≠ 0)
    (hit : ∀ x y, x ≠ y → ∃ d, (∑ i, if c x i = c y i then 0 else w i) = v d) :
    Fintype.card X ≤ (Fintype.card I + 1) ^ Fintype.card D := by
  classical
  let t : X → ℝ := fun x => ∑ i, if c x i then w i else 0
  let u : X → I → ℝ := fun x i => if c x i then -w i else w i
  let z : I → X → ℝ := fun i y => if c y i then 1 else 0
  let A : D → X → Option I → ℝ := fun d x j => match j with
    | none => 1 - t x / v d
    | some i => -u x i / v d
  let B : D → Option I → X → ℝ := fun _ j y => match j with
    | none => 1
    | some i => z i y
  have hd (x y : X) :
      (∑ i, if c x i = c y i then (0:ℝ) else w i) = t x + ∑ i, u x i * z i y := by
    unfold t
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases h : c x i <;> cases k : c y i <;> simp [h, k, u, z]
  have hf (d : D) (x y : X) : (∑ j, A d x j * B d j y) =
      1 - (∑ i, if c x i = c y i then 0 else w i) / v d := by
    rw [Fintype.sum_option, hd]
    simp only [A, B, mul_one]
    simp_rw [neg_div, neg_mul, div_mul_eq_mul_div]
    rw [Finset.sum_neg_distrib, ← Finset.sum_div, add_div]
    ring
  have hh := product_rank_bound A B (by intro x; simp [hf])
    (by
      intro x y hxy
      obtain ⟨d, h⟩ := hit x y hxy
      apply Finset.prod_eq_zero (Finset.mem_univ d)
      rw [hf, h, div_self (hv d), sub_self])
  simpa using hh


section Blocks
variable {I : Type*} [Fintype I] [DecidableEq I]
variable (q : I → ℕ) (hq : ∀ i, 0 < q i)
variable (hc : ∀ i j, i ≠ j → (q i).Coprime (q j))

include hc in
omit [Fintype I] [DecidableEq I] in
private theorem sigma_blocks (s : Finset I) :
    σ 1 (∏ i ∈ s, q i) = ∏ i ∈ s, σ 1 (q i) :=
  isMultiplicative_sigma.map_prod q s (fun i _ j _ hij => hc i j hij)

include hq in
omit [Fintype I] [DecidableEq I] in
private theorem blocks_pos (s : Finset I) : 0 < ∏ i ∈ s, q i :=
  Finset.prod_pos fun i _ => hq i

include hq hc in
omit [Fintype I] in
private theorem difference_collision (s t : Finset I)
    (hne : (∏ i ∈ s, q i) ≠ ∏ i ∈ t, q i)
    (he : (∏ i ∈ s, q i) * σ 1 (∏ i ∈ s, q i) =
          (∏ i ∈ t, q i) * σ 1 (∏ i ∈ t, q i)) :
    ∃ m : ℕ, 2 ≤ m ∧
      ((∏ i ∈ (s \ t) ∪ (t \ s), q i) * m) ∣
        ((∏ i ∈ s, q i) * σ 1 (∏ i ∈ s, q i)) ∧
      (∏ i ∈ (s \ t) ∪ (t \ s), σ 1 (q i)) =
        (∏ i ∈ (s \ t) ∪ (t \ s), q i) * m^2 := by
  let a := ∏ i ∈ s \ t, q i
  let b := ∏ i ∈ t \ s, q i
  have hd : Disjoint (s \ t) (t \ s) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp hj).1
  have hab : a.Coprime b := by
    apply Nat.Coprime.prod_left
    intro i hi
    apply Nat.Coprime.prod_right
    intro j hj
    exact hc i j (fun h => (Finset.disjoint_left.mp hd) hi (h ▸ hj))
  have cancel (f : I → ℕ) (hf : ∀ i, 0 < f i)
      (h : (∏ i ∈ s, f i) = ∏ i ∈ t, f i) :
      (∏ i ∈ s \ t, f i) = ∏ i ∈ t \ s, f i := by
    rw [← Finset.prod_inter_mul_prod_sdiff s t f,
      ← Finset.prod_inter_mul_prod_sdiff t s f, Finset.inter_comm t s] at h
    exact Nat.eq_of_mul_eq_mul_left (Finset.prod_pos fun i _ => hf i) h
  have hne' : a ≠ b := by
    intro h
    apply hne
    rw [← Finset.prod_inter_mul_prod_sdiff s t q,
      ← Finset.prod_inter_mul_prod_sdiff t s q, Finset.inter_comm t s]
    exact congrArg _ h
  have hh : a * σ 1 a = b * σ 1 b := by
    unfold a b
    simp only [sigma_blocks q hc, ← Finset.prod_mul_distrib] at he ⊢
    exact cancel _ (fun i => Nat.mul_pos (hq i) (sigma_pos_iff.mpr (hq i))) he
  obtain ⟨m, hm, hma, _, heq⟩ := coprime_collision
    (blocks_pos q hq _) (blocks_pos q hq _) hab hne' hh
  refine ⟨m, hm, ?_, ?_⟩
  · rw [Finset.prod_union hd]
    change a*b*m ∣ (∏ i ∈ s, q i) * σ 1 (∏ i ∈ s, q i)
    rw [mul_assoc, ← hma]
    apply Nat.mul_dvd_mul
    · exact Finset.prod_dvd_prod_of_subset _ _ q Finset.sdiff_subset
    · rw [sigma_blocks q hc (s \ t), sigma_blocks q hc s]
      exact Finset.prod_dvd_prod_of_subset _ _ _ Finset.sdiff_subset
  · rw [← sigma_blocks q hc, Finset.prod_union hd]
    exact heq

include hq in
omit [Fintype I] [DecidableEq I] in
private theorem blocks_log (s : Finset I) :
    (∑ i ∈ s, Real.log ((σ 1 (q i) : ℝ) / q i)) =
    Real.log (((∏ i ∈ s, σ 1 (q i) : ℕ) : ℝ) / ((∏ i ∈ s, q i : ℕ) : ℝ)) := by
  have hpos (i : I) : (0:ℝ) < (σ 1 (q i) : ℕ) := by
    exact_mod_cast (sigma_pos_iff.mpr (hq i) : 0 < σ 1 (q i))
  have hpos' (i : I) : (0:ℝ) < (q i : ℝ) := by exact_mod_cast hq i
  push_cast
  rw [← Finset.prod_div_distrib, Real.log_prod]
  exact fun i _ => (div_pos (hpos i) (hpos' i)).ne'

include hq hc in
theorem profile_distance (s t : Finset I)
    (hne : (∏ i ∈ s, q i) ≠ ∏ i ∈ t, q i)
    (he : (∏ i ∈ s, q i) * σ 1 (∏ i ∈ s, q i) =
          (∏ i ∈ t, q i) * σ 1 (∏ i ∈ t, q i)) :
    ∃ m : ℕ, 2 ≤ m ∧
      ((∏ i ∈ (s \ t) ∪ (t \ s), q i) * m) ∣ ((∏ i ∈ s, q i) * σ 1 (∏ i ∈ s, q i)) ∧
      (∏ i, q i) * m^2 ≤ σ 1 (∏ i, q i) ∧
      σ 1 (∏ i ∈ (s \ t) ∪ (t \ s), q i) =
        (∏ i ∈ (s \ t) ∪ (t \ s), q i) * m^2 ∧
      (∑ i, if decide (i ∈ s) = decide (i ∈ t) then 0
            else Real.log ((σ 1 (q i) : ℝ) / q i)) = 2 * Real.log (m : ℝ) := by
  obtain ⟨m, hm, hdiv, hR⟩ := difference_collision q hq hc s t hne he
  let R := (s \ t) ∪ (t \ s)
  change (∏ i ∈ R, σ 1 (q i)) = (∏ i ∈ R, q i) * m^2 at hR
  have hpos := blocks_pos q hq R
  refine ⟨m, hm, hdiv, ?_, (sigma_blocks q hc R).trans hR, ?_⟩
  · rw [sigma_blocks q hc, ← Finset.prod_sdiff (s₁ := R) (s₂ := univ) (f := q) (Finset.subset_univ _),
      ← Finset.prod_sdiff (s₁ := R) (s₂ := univ) (f := fun i => σ 1 (q i)) (Finset.subset_univ _), hR, mul_assoc]
    exact Nat.mul_le_mul_right _ (Finset.prod_le_prod' (fun i _ => self_le_sigma _ (hq i).ne'))
  · have hid : (∑ i, if decide (i ∈ s) = decide (i ∈ t) then (0:ℝ)
           else Real.log ((σ 1 (q i) : ℝ) / q i)) =
        ∑ i ∈ R, Real.log ((σ 1 (q i) : ℝ) / q i) := by
      simp_rw [← ite_not (decide (_ ∈ s) = decide (_ ∈ t))]
      rw [← Finset.sum_filter]
      congr 1
      ext i
      by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [hs, ht, R]
    rw [hid, blocks_log q hq R, hR]
    have hp : ((∏ i ∈ R, q i : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
    rw [Nat.cast_mul, mul_div_cancel_left₀ _ hp, Nat.cast_pow, Real.log_pow]
    norm_num

end Blocks

theorem unitary_sector_bound (n : ℕ) (hn : n ≠ 0) (F : Finset ℕ)
    (hU : ∀ k ∈ F, k.Coprime (σ 1 k))
    (hE : ∀ k ∈ F, k * σ 1 k = n)
    (hbit : ∀ k ∈ F, ∀ l ∈ F, (2 ∈ k.primeFactors ↔ 2 ∈ l.primeFactors))
    (L : Finset ℕ) (hL : ∀ m ∈ L, 2 ≤ m)
    (hcov : ∀ r m : ℕ, r ∣ n → r.Coprime (n/r) → m ∣ n/r → Odd r → 2 ≤ m → σ 1 r = r*m^2 → m ∈ L) :
    F.card ≤ (n.primeFactors.card + 1)^L.card := by
  classical
  let I := ↥n.primeFactors
  let q : I → ℕ := fun p => p.val ^ n.factorization p
  let s : ↥F → Finset I := fun k => univ.filter fun p => p.val ∈ k.val.primeFactors
  have hP : (∏ i, q i) = n := (Nat.prod_primeFactors_coe_pow_factorization hn).symm
  have hq (i : I) : 0 < q i := pow_pos (Nat.prime_of_mem_primeFactors i.property).pos _
  have hc (i j : I) (hij : i ≠ j) : (q i).Coprime (q j) :=
    Nat.pairwise_coprime_pow_primeFactors_factorization hij
  have hval (k : ↥F) : (∏ i ∈ s k, q i) = k.val := by
    have he := hE k k.property
    have hk : k.val ≠ 0 := by intro hz; simp [hz] at he; exact hn he.symm
    have hkdiv : k.val ∣ n := ⟨_, he.symm⟩
    have hsub := Nat.primeFactors_mono hkdiv hn
    have hpow (i : ℕ) (hi : i ∈ k.val.primeFactors) :
        n.factorization i = k.val.factorization i := by
      rw [← he]
      exact Nat.factorization_eq_of_coprime_left (hU k k.property) (by simpa only [Nat.primeFactors, List.mem_toFinset] using hi)
    change (∏ i ∈ univ.filter (fun p : ↥n.primeFactors => p.val ∈ k.val.primeFactors),
        i.val ^ n.factorization i.val) = k.val
    rw [Finset.prod_filter]
    rw [Finset.prod_coe_sort n.primeFactors (fun i : ℕ => if i ∈ k.val.primeFactors then i ^ n.factorization i else 1)]
    rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
    conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hk]
    exact Finset.prod_congr rfl fun i hi => congrArg ((i : ℕ) ^ ·) (hpow i hi)
  let w : I → ℝ := fun i => Real.log ((σ 1 (q i) : ℝ) / q i)
  have hh := weighted_distance_bound (X := ↥F) (I := I) (D := ↥L)
    (fun k i => decide (i ∈ s k)) w (fun d => 2 * Real.log (d.val : ℝ))
    (fun d => (mul_pos (by norm_num) (Real.log_pos (show 1 < (d.val : ℝ) by
      exact_mod_cast (hL d d.property)))).ne')
    (by
      intro k l hkl
      have hv : (∏ i ∈ s k, q i) ≠ ∏ i ∈ s l, q i := by
        simpa [hval] using (Subtype.val_injective.ne hkl : k.val ≠ l.val)
      obtain ⟨m, hm, hdiv, _, hR, hd⟩ := profile_distance q hq hc (s k) (s l) hv (by
        simp only [hval, hE _ k.property, hE _ l.property])
      let T := (s k \ s l) ∪ (s l \ s k)
      let r := ∏ i ∈ T, q i
      have hr : r ∣ n := hP ▸ Finset.prod_dvd_prod_of_subset _ _ q (Finset.subset_univ T)
      have hrpos : 0 < r := blocks_pos q hq T
      have hmn : r*m ∣ n := by simpa only [hval, hE _ k.property] using hdiv
      have hmd : m ∣ n/r := by
        obtain ⟨v, hv⟩ := hmn
        exact ⟨v, by rw [hv, mul_assoc, Nat.mul_div_cancel_left _ hrpos]⟩
      have hru : r.Coprime (n/r) := by
        have hfac := Finset.prod_sdiff (f := q) (Finset.subset_univ T)
        change (∏ i ∈ univ \ T, q i) * r = ∏ i, q i at hfac
        rw [← hP, ← hfac, Nat.mul_div_cancel _ hrpos]
        apply Nat.Coprime.prod_left
        intro i hi
        apply Nat.Coprime.prod_right
        intro j hj
        exact hc i j (fun hij => (mem_sdiff.mp hj).2 (hij ▸ hi))
      have hrOdd : Odd r := by
        apply Nat.coprime_two_left.mp
        apply Nat.Coprime.prod_right
        intro i hi
        have h2 : i.val ≠ 2 := by
          intro hi2
          have hb := hbit k k.property l l.property
          have hmem (x : ↥F) : i ∈ s x ↔ 2 ∈ x.val.primeFactors := by
            change i ∈ univ.filter _ ↔ _
            rw [mem_filter]
            simp only [mem_univ, true_and, hi2]
          rcases mem_union.mp hi with h | h
          · exact (mem_sdiff.mp h).2 ((hmem l).mpr (hb.mp ((hmem k).mp (mem_sdiff.mp h).1)))
          · exact (mem_sdiff.mp h).2 ((hmem k).mpr (hb.mpr ((hmem l).mp (mem_sdiff.mp h).1)))
        exact (Nat.coprime_primes Nat.prime_two (Nat.prime_of_mem_primeFactors i.property)).mpr
          (Ne.symm h2) |>.pow_right _
      exact ⟨⟨m, hcov r m hr hru hmd hrOdd hm hR⟩, hd⟩)
  simpa [I] using hh

theorem unitary_card_spectrum (n : ℕ) (hn : n ≠ 0)
    (L : Finset ℕ) (hL : ∀ m ∈ L, 2 ≤ m)
    (hcov : ∀ r m : ℕ, r ∣ n → r.Coprime (n/r) → m ∣ n/r → Odd r → 2 ≤ m → σ 1 r = r*m^2 → m ∈ L) :
    (n.divisors.filter fun k => k * σ 1 k = n ∧ k.Coprime (σ 1 k)).card ≤
      2 * (n.primeFactors.card + 1)^L.card := by
  classical
  let S := n.divisors.filter fun k => k * σ 1 k = n ∧ k.Coprime (σ 1 k)
  let P := fun k : ℕ => 2 ∈ k.primeFactors
  have hb (F : Finset ℕ) (sub : F ⊆ S)
      (h : ∀ k ∈ F, ∀ l ∈ F, (2 ∈ k.primeFactors ↔ 2 ∈ l.primeFactors)) :
      F.card ≤ (n.primeFactors.card + 1)^L.card :=
    unitary_sector_bound n hn F (fun _ hk => (mem_filter.mp (sub hk)).2.2)
      (fun _ hk => (mem_filter.mp (sub hk)).2.1) h L hL hcov
  have h₁ := hb (S.filter P) (Finset.filter_subset ..) (by
    intro k hk l hl; exact iff_of_true (mem_filter.mp hk).2 (mem_filter.mp hl).2)
  have h₂ := hb (S.filter fun k => ¬P k) (Finset.filter_subset ..) (by
    intro k hk l hl; exact iff_of_false (mem_filter.mp hk).2 (mem_filter.mp hl).2)
  change S.card ≤ _
  have he := Finset.card_filter_add_card_filter_not (s := S) P
  omega

/-- The two parity classes each have at most one nonzero distance in this case. -/
theorem unitary_card_bound (n : ℕ) (hn : n ≠ 0)
    (hExc : ¬ Set.Nontrivial {m : ℕ | 2 ≤ m ∧ ∃ r : ℕ, r ∣ n ∧ r.Coprime (n/r) ∧ m ∣ n/r ∧ Odd r ∧ σ 1 r = r*m^2}) :
    (n.divisors.filter fun k => k * σ 1 k = n ∧ k.Coprime (σ 1 k)).card ≤
      2 * (n.primeFactors.card + 1) := by
  classical
  let A := {m : ℕ | 2 ≤ m ∧ ∃ r : ℕ, r ∣ n ∧ r.Coprime (n/r) ∧ m ∣ n/r ∧ Odd r ∧ σ 1 r = r*m^2}
  have hsub : A.Subsingleton := Set.not_nontrivial_iff.mp hExc
  by_cases hne : A.Nonempty
  · obtain ⟨d, hd⟩ := hne
    have h := unitary_card_spectrum n hn {d} (by simpa using hd.1)
      (fun r m hr hru hmd ho hm he => Finset.mem_singleton.mpr (hsub ⟨hm, r, hr, hru, hmd, ho, he⟩ hd))
    simpa using h
  · have h := unitary_card_spectrum n hn {2} (by simp)
      (fun r m hr hru hmd ho hm he => (hne ⟨m, hm, r, hr, hru, hmd, ho, he⟩).elim)
    simpa using h


/-- Split off the full powers of primes that divide both k and its divisor sum. -/
theorem split_core (k : ℕ) (hk : k ≠ 0) :
    let c := ∏ p ∈ k.primeFactors with p ∣ σ 1 k, p ^ k.factorization p
    ∃ u : ℕ, k = c*u ∧ c.Coprime u ∧ u.Coprime (σ 1 u) ∧
      k * σ 1 k = (c * σ 1 c) * (u * σ 1 u) := by
  classical
  let c := ∏ p ∈ k.primeFactors with p ∣ σ 1 k, p ^ k.factorization p
  let u := ∏ p ∈ k.primeFactors with ¬ p ∣ σ 1 k, p ^ k.factorization p
  have he : k = c*u := by
    unfold c u
    rw [Finset.prod_filter_mul_prod_filter_not]
    exact Nat.prod_primeFactors_pow_factorization hk
  have hcu : c.Coprime u := by
    apply Nat.Coprime.prod_left
    intro p hp
    apply Nat.Coprime.prod_right
    intro q hq
    obtain ⟨hp', hpσ⟩ := mem_filter.mp hp
    obtain ⟨hq', hqσ⟩ := mem_filter.mp hq
    apply Nat.Coprime.pow
    apply (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp')
        (Nat.prime_of_mem_primeFactors hq')).mpr
    rintro rfl
    exact hqσ hpσ
  have hus : u.Coprime (σ 1 k) := by
    apply Nat.Coprime.prod_left
    intro p hp
    obtain ⟨hp', hpσ⟩ := mem_filter.mp hp
    exact ((Nat.prime_of_mem_primeFactors hp').coprime_iff_not_dvd.mpr hpσ).pow_left _
  have hs : σ 1 k = σ 1 c * σ 1 u :=
    (congrArg (σ 1) he).trans (isMultiplicative_sigma.map_mul_of_coprime hcu)
  refine ⟨u, he, hcu, hus.of_dvd_right (hs ▸ dvd_mul_left _ _), ?_⟩
  change k * σ 1 k = (c * σ 1 c) * (u * σ 1 u)
  calc k * σ 1 k = (c*u) * (σ 1 c * σ 1 u) := congrArg₂ (·*·) he hs
       _ = _ := by ring

/-- The first open input counts distinct products of the full shared prime powers. -/
def H1 : Prop :=
  ∃ a : ℕ, ∀ᶠ n : ℕ in Filter.atTop,
    (((n.divisors.filter fun k => k ≤ Nat.sqrt n ∧ k * σ 1 k = n).image
      (fun k => ∏ p ∈ k.primeFactors with p ∣ σ 1 k, p ^ k.factorization p)).card : ℝ)
      ≤ (Real.log n)^a

/-- Only unitary preimages at targets with odd divisors of two distinct
nontrivial square abundancies require an estimate here. -/
def H2 : Prop :=
  ∃ b : ℕ, ∀ t : ℕ, 0 < t →
    (Set.Nontrivial {m : ℕ | 2 ≤ m ∧ ∃ r : ℕ, r ∣ t ∧ r.Coprime (t/r) ∧ m ∣ t/r ∧ Odd r ∧ σ 1 r = r*m^2}) →
    (((t.divisors.filter fun u => u * σ 1 u = t ∧ u.Coprime (σ 1 u)).card : ℝ)
      ≤ (2 + Real.log t)^b)

/-- Each fixed core leaves an injective map into one unitary fiber. -/
theorem core_fiber_bound (n c : ℕ) (hn : 0 < n)
    (S : Finset ℕ) (hS : ∀ k ∈ S, k * σ 1 k = n)
    (hc : ∀ k ∈ S, (∏ p ∈ k.primeFactors with p ∣ σ 1 k, p ^ k.factorization p) = c) :
    let t := n / (c * σ 1 c)
    S.card ≤ (t.divisors.filter fun u => u * σ 1 u = t ∧ u.Coprime (σ 1 u)).card := by
  classical
  change S.card ≤ ((n / (c * σ 1 c)).divisors.filter _).card
  apply Finset.card_le_card_of_injOn (fun k => k / c)
  · intro k hk
    have hkn := hS k hk
    have hk0 : k ≠ 0 := by rintro rfl; simp at hkn; omega
    obtain ⟨u, he, _, hu, hprod⟩ := split_core k hk0
    rw [hc k hk] at he hprod
    have hc0 : c ≠ 0 := by rintro rfl; simp_all
    have hcσ : 0 < c * σ 1 c := Nat.mul_pos (Nat.pos_of_ne_zero hc0)
      (sigma_pos 1 c hc0)
    have hu0 : u ≠ 0 := by rintro rfl; simp_all
    have ht : n / (c * σ 1 c) = u * σ 1 u := by
      rw [← hkn, hprod, Nat.mul_div_cancel_left _ hcσ]
    have hkc : k / c = u := by rw [he, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hc0)]
    change k / c ∈ (n / (c * σ 1 c)).divisors.filter _
    rw [hkc, ht, mem_filter, Nat.mem_divisors]
    exact ⟨⟨dvd_mul_right _ _, Nat.mul_ne_zero hu0 (sigma_pos 1 u hu0).ne'⟩, rfl, hu⟩
  · intro k hk l hl heq
    have hdiv (v : ℕ) (hv : v ∈ S) : c ∣ v := by
      have hv0 : v ≠ 0 := by rintro rfl; have := hS 0 hv; simp_all
      obtain ⟨u, he, _⟩ := split_core v hv0
      exact ⟨u, (hc v hv) ▸ he⟩
    calc k = k / c * c := (Nat.div_mul_cancel (hdiv k hk)).symm
         _ = l / c * c := congrArg (· * c) heq
         _ = l := Nat.div_mul_cancel (hdiv l hl)


private theorem prime_count_log {t : ℕ} (ht : 0 < t) :
    (t.primeFactors.card : ℝ) ≤ 2 * Real.log t := by
  have hN : 2 ^ t.primeFactors.card ≤ t := calc
    _ = ∏ _p ∈ t.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ t.primeFactors, p :=
      Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ t := Nat.le_of_dvd ht t.prod_primeFactors_dvd
  have hr : (2 : ℝ) ^ t.primeFactors.card ≤ (t : ℝ) := by exact_mod_cast hN
  have hh := Real.log_le_log (by positivity) hr
  rw [Real.log_pow] at hh
  have h₂ : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  nlinarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg t.primeFactors.card : (0:ℝ) ≤ _)]

private theorem unitary_uniform {b : ℕ}
    (hex : ∀ t : ℕ, 0 < t →
      (Set.Nontrivial {m : ℕ | 2 ≤ m ∧ ∃ r : ℕ, r ∣ t ∧ r.Coprime (t/r) ∧ m ∣ t/r ∧ Odd r ∧ σ 1 r = r*m^2}) →
      (((t.divisors.filter fun u => u * σ 1 u = t ∧ u.Coprime (σ 1 u)).card : ℝ)
        ≤ (2 + Real.log t)^b))
    {n t : ℕ} (ht : 0 < t) (htn : t ≤ n) (hL : 6 ≤ Real.log n) :
    (((t.divisors.filter fun u => u * σ 1 u = t ∧ u.Coprime (σ 1 u)).card : ℝ)
      ≤ (Real.log n)^(2*(b+1))) := by
  have hlog : Real.log (t : ℝ) ≤ Real.log n :=
    Real.log_le_log (by exact_mod_cast ht) (by exact_mod_cast htn)
  have hbase : 1 ≤ Real.log n := by linarith
  have hpow : 2 + Real.log (t : ℝ) ≤ Real.log n ^ 2 := by nlinarith [sq_nonneg (Real.log n - 3)]
  by_cases he : Set.Nontrivial {m : ℕ | 2 ≤ m ∧ ∃ r : ℕ, r ∣ t ∧ r.Coprime (t/r) ∧ m ∣ t/r ∧ Odd r ∧ σ 1 r = r*m^2}
  · apply (hex t ht he).trans
    calc (2 + Real.log (t : ℝ)) ^ b ≤ (Real.log n ^ 2)^b := by
          gcongr
         _ = Real.log n ^ (2*b) := (pow_mul ..).symm
         _ ≤ _ := pow_le_pow_right₀ hbase (by omega)
  · have hnat := unitary_card_bound t ht.ne' he
    have hreal : (((t.divisors.filter fun u => u * σ 1 u = t ∧ u.Coprime (σ 1 u)).card : ℝ))
        ≤ 2 * ((t.primeFactors.card : ℝ) + 1) := by exact_mod_cast hnat
    apply hreal.trans
    calc 2 * ((t.primeFactors.card : ℝ) + 1) ≤ Real.log n ^ 2 := by
          nlinarith [prime_count_log ht, sq_nonneg (Real.log n - 3)]
         _ ≤ _ := pow_le_pow_right₀ hbase (by omega)

theorem main : H1 → H2 → OMA.R_Erdos1060_erdos_1060_parts_ii_R1.H2 := by
  classical
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  refine ⟨a + 2*(b+1), ?_⟩
  have hlim : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ha, hlim.eventually_ge_atTop 6, Filter.eventually_ge_atTop 1] with n hcount hL hn
  let S := n.divisors.filter fun k => k ≤ Nat.sqrt n ∧ k * σ 1 k = n
  let c : ℕ → ℕ := fun k => ∏ p ∈ k.primeFactors with p ∣ σ 1 k, p ^ k.factorization p
  change ((S.image c).card : ℝ) ≤ Real.log n ^ a at hcount
  change (S.card : ℝ) ≤ _
  have hE (k : ℕ) (hk : k ∈ S) : k * σ 1 k = n := (mem_filter.mp hk).2.2
  have hpt (v : ℕ) (hv : v ∈ S.image c) :
      ((S.filter fun k => c k = v).card : ℝ) ≤ Real.log n ^ (2*(b+1)) := by
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hv
    let t := n / (c k * σ 1 (c k))
    have hk0 : k ≠ 0 := by intro h; have hzero := hE k hk; rw [h, zero_mul] at hzero; omega
    obtain ⟨u, he, _, _, hprod⟩ := split_core k hk0
    change k = c k * u at he
    change k * σ 1 k = (c k * σ 1 (c k)) * (u * σ 1 u) at hprod
    have hcv : c k ≠ 0 := by intro hz; simp [hz] at he; exact hk0 he
    have hu0 : u ≠ 0 := by intro h; exact hk0 (by simpa [h] using he)
    have ht : 0 < t := by
      change 0 < n / _
      rw [← hE k hk, hprod, Nat.mul_div_cancel_left _ (Nat.mul_pos
        (Nat.pos_of_ne_zero hcv) (sigma_pos 1 _ hcv))]
      exact Nat.mul_pos (Nat.pos_of_ne_zero hu0) (sigma_pos 1 _ hu0)
    have hbound := core_fiber_bound n (c k) hn (S.filter fun l => c l = c k)
      (fun l hl => hE l (mem_filter.mp hl).1) (fun _ hl => (mem_filter.mp hl).2)
    apply le_trans (by exact_mod_cast hbound : _ ≤
      ((t.divisors.filter fun u => u * σ 1 u = t ∧ u.Coprime (σ 1 u)).card : ℝ))
    exact unitary_uniform hb ht (Nat.div_le_self ..) hL
  calc (S.card : ℝ) = ∑ v ∈ S.image c, ((S.filter fun k => c k = v).card : ℝ) := by
          exact_mod_cast Finset.card_eq_sum_card_image c S
       _ ≤ ∑ _v ∈ S.image c, Real.log n ^ (2*(b+1)) := Finset.sum_le_sum hpt
       _ = ((S.image c).card : ℝ) * Real.log n ^ (2*(b+1)) := by simp
       _ ≤ _ := by rw [pow_add]; gcongr

end OMA.R_Erdos1060_erdos_1060_parts_ii_R1_H2_R1
