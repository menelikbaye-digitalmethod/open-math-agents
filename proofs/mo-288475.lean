import OMAStatements.S_mo_288475

open scoped BigOperators

namespace OMA.P_mo_288475

open OMA.S_mo_288475 Polynomial

section Commutators

variable {k A : Type*} [Field k] [Ring A] [Algebra k A]

private def commutator (u : A) : A →ₗ[k] A :=
  LinearMap.mulLeft k u - LinearMap.mulRight k u

private theorem commutator_apply (u v : A) :
    commutator (k := k) u v = u * v - v * u := rfl

private theorem commutator_mul (u v w : A) :
    commutator (k := k) u (v * w) =
      commutator (k := k) u v * w + v * commutator (k := k) u w := by
  simp only [commutator_apply]
  noncomm_ring

private theorem commutator_self_pow (u : A) (n : ℕ) :
    commutator (k := k) u (u ^ n) = 0 := by
  rw [commutator_apply, ← pow_succ', ← pow_succ, sub_self]

private theorem commutator_pow_succ (u v : A) (t : k)
    (h : commutator (k := k) u v = t • (1 : A)) (n : ℕ) :
    commutator (k := k) u (v ^ (n + 1)) = (↑(n + 1) : k) • (t • v ^ n) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ v (n + 1), commutator_mul, ih, h, smul_mul_assoc, smul_mul_assoc,
      mul_smul_comm, mul_one, ← pow_succ]
    simp only [Nat.cast_add, Nat.cast_one, add_smul, one_smul]

end Commutators

section Independence

variable {k V M : Type*} [Field k] [CharZero k]
  [AddCommGroup V] [Module k V] [AddCommGroup M] [Module k M]

/-- A linear operator lowering the index of a family of maps forces their images
to be independent across indices if the map at index zero is injective. -/
private theorem lowering_relation (D : M →ₗ[k] M) (f : ℕ → V →ₗ[k] M)
    (hf : Function.Injective (f 0)) (hzero : ∀ a, D (f 0 a) = 0)
    (hsucc : ∀ n a, D (f (n + 1) a) = f n ((↑(n + 1) : k) • a))
    (n : ℕ) (c : Fin n → V) (hc : ∑ i : Fin n, f (i : ℕ) (c i) = 0) :
    ∀ i, c i = 0 := by
  induction n with
  | zero => intro i; exact i.elim0
  | succ n ih =>
    have h := congrArg D hc
    rw [map_zero, map_sum, Fin.sum_univ_succ] at h
    simp only [Fin.val_zero, hzero, zero_add, Fin.val_succ, hsucc] at h
    have hz (i : Fin n) : c i.succ = 0 :=
      (smul_eq_zero.mp (ih (fun j => (↑((j : ℕ) + 1) : k) • c j.succ) h i)).resolve_left
        (by exact_mod_cast Nat.succ_ne_zero (i : ℕ))
    rw [Fin.sum_univ_succ] at hc
    have hfirst : c 0 = 0 := hf (by simpa [hz] using hc)
    exact Fin.cases hfirst hz

variable {A : Type*} [Ring A] [Nontrivial A] [Algebra k A]

private theorem ordered_relation (p q : A) (hpq : q * p - p * q = 1)
    (n m : ℕ) (c : Fin n → Fin m → k)
    (hc : ∑ i : Fin n, ∑ j : Fin m, c i j • (p ^ (i : ℕ) * q ^ (j : ℕ)) = 0) :
    ∀ i j, c i j = 0 := by
  have hp : commutator (k := k) q p = (1 : k) • (1 : A) := by
    simpa [commutator_apply] using hpq
  have hq : commutator (k := k) p q = (-1 : k) • (1 : A) := by
    rw [commutator_apply, ← neg_sub, hpq, neg_smul, one_smul]
  let g (j : ℕ) : k →ₗ[k] A := LinearMap.toSpanSingleton k A (q ^ j)
  have hg (b : Fin m → k) (hb : ∑ j : Fin m, b j • q ^ (j : ℕ) = 0) :
      ∀ j, b j = 0 := by
    refine lowering_relation (-commutator (k := k) p) g ?_ ?_ ?_ m b hb
    · simpa only [g, pow_zero, LinearMap.toSpanSingleton_one_eq_algebraLinearMap,
        Algebra.coe_linearMap] using
        (algebraMap k A).injective
    · intro a
      simp [g, commutator_apply, map_smul]
    · intro j a
      simp [g, map_smul, commutator_pow_succ p q (-1 : k) hq, smul_comm a, smul_smul]
  let Q : (Fin m → k) →ₗ[k] A := Fintype.linearCombination k (fun j => q ^ (j : ℕ))
  have hQ : Function.Injective Q := by
    apply (LinearMap.ker_eq_bot).mp
    apply (LinearMap.ker_eq_bot').mpr
    intro b hb
    exact funext (hg b (by simpa only [Q, Fintype.linearCombination_apply] using hb))
  have hcomm (b : Fin m → k) : commutator (k := k) q (Q b) = 0 := by
    simp [Q, Fintype.linearCombination_apply, map_sum, map_smul, commutator_self_pow]
  let f (i : ℕ) : (Fin m → k) →ₗ[k] A := (LinearMap.mulLeft k (p ^ i)).comp Q
  have hrel : ∑ i : Fin n, f (i : ℕ) (c i) = 0 := by
    simpa only [f, Q, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      Fintype.linearCombination_apply, Finset.mul_sum, mul_smul_comm] using hc
  have hcz : ∀ i, c i = 0 := by
    refine lowering_relation (commutator (k := k) q) f ?_ ?_ ?_ n c hrel
    · simpa [f] using hQ
    · simpa [f] using hcomm
    · intro i b
      simp [f, commutator_mul, commutator_pow_succ q p 1 hp, hcomm]
  exact fun i j => congrFun (hcz i) j

end Independence

section Filtration

variable {k A : Type*} [Field k] [Ring A] [Algebra k A]

/-- Words of length at most one belong to this subspace. -/
private def wordSpan (x y : A) : Submodule k A := Submodule.span k {1, x, y}

private def orderedMonomial (x y : A) {n : ℕ} (ij : Fin (n + 1) × Fin (n + 1)) : A :=
  x ^ (ij.1 : ℕ) * y ^ (ij.2 : ℕ)

private def orderedSpan (x y : A) (n : ℕ) : Submodule k A :=
  Submodule.span k (Set.range (orderedMonomial x y (n := n)))

private theorem orderedMonomial_mem (x y : A) {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    x ^ i * y ^ j ∈ orderedSpan (k := k) x y n :=
  Submodule.subset_span ⟨(⟨i, Nat.lt_succ_of_le hi⟩, ⟨j, Nat.lt_succ_of_le hj⟩), rfl⟩

private theorem wordSpan_mul_le (x y : A) (h : y * x - x * y = 1) (n : ℕ) :
    wordSpan (k := k) x y * orderedSpan x y n ≤ orderedSpan x y (n + 1) := by
  have hcomm : commutator (k := k) y x = (1 : k) • (1 : A) := by
    simpa [commutator_apply] using h
  rw [wordSpan, orderedSpan, Submodule.span_mul_span, Submodule.span_le]
  rintro _ ⟨u, hu, _, ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, rfl⟩, rfl⟩
  change u * (x ^ i * y ^ j) ∈ orderedSpan (k := k) x y (n + 1)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
  rcases hu with hu | hu | hu
  · rw [hu, one_mul]
    exact orderedMonomial_mem x y (by omega) (by omega)
  · rw [hu, ← mul_assoc, ← pow_succ']
    exact orderedMonomial_mem x y (by omega) (by omega)
  · rw [hu]
    cases i with
    | zero =>
      simpa only [pow_zero, one_mul, pow_succ'] using
        (orderedMonomial_mem (k := k) x y (i := 0) (j := j + 1)
          (n := n + 1) (by omega) (by omega))
    | succ i =>
      have hyx : y * x ^ (i + 1) = (↑(i + 1) : k) • x ^ i + x ^ (i + 1) * y :=
        sub_eq_iff_eq_add.mp (by
          simpa only [commutator_apply, one_smul] using commutator_pow_succ y x 1 hcomm i)
      rw [← mul_assoc, hyx, add_mul, smul_mul_assoc, mul_assoc (x ^ (i + 1)), ← pow_succ']
      exact (orderedSpan x y (n + 1)).add_mem
        ((orderedSpan x y (n + 1)).smul_mem _ (orderedMonomial_mem x y (by omega) (by omega)))
        (orderedMonomial_mem x y (by omega) (by omega))

private theorem wordSpan_pow_le (x y : A) (h : y * x - x * y = 1) (n : ℕ) :
    wordSpan (k := k) x y ^ n ≤ orderedSpan x y n := by
  induction n with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simpa only [pow_zero, one_mul] using
      (orderedMonomial_mem (k := k) x y (n := 0) (i := 0) (j := 0) le_rfl le_rfl)
  | succ n ih =>
    rw [pow_succ']
    exact (mul_le_mul_right ih _).trans (wordSpan_mul_le x y h n)

private theorem wordSpan_pow_mono (x y : A) :
    Monotone (fun n : ℕ => wordSpan (k := k) x y ^ n) := by
  intro m n hmn
  apply pow_le_pow_right' _ hmn
  exact Submodule.one_le.mpr (Submodule.subset_span (by simp))

private theorem exists_mem_wordSpan_pow (x y : A) {a : A} (ha : a ∈ Algebra.adjoin k {x, y}) :
    ∃ n : ℕ, a ∈ wordSpan (k := k) x y ^ n := by
  induction ha using Algebra.adjoin_induction with
  | mem u hu =>
    refine ⟨1, ?_⟩
    rw [pow_one]
    exact Submodule.subset_span (Set.mem_insert_of_mem _ hu)
  | algebraMap r => exact ⟨0, by simpa only [pow_zero] using Submodule.algebraMap_mem r⟩
  | add u v _ _ hu hv =>
    obtain ⟨m, hm⟩ := hu
    obtain ⟨n, hn⟩ := hv
    exact ⟨max m n, Submodule.add_mem _
      (wordSpan_pow_mono x y (le_max_left m n) hm)
      (wordSpan_pow_mono x y (le_max_right m n) hn)⟩
  | mul u v _ _ hu hv =>
    obtain ⟨m, hm⟩ := hu
    obtain ⟨n, hn⟩ := hv
    exact ⟨m + n, by rw [pow_add]; exact Submodule.mul_mem_mul hm hn⟩

end Filtration

private theorem derivative_commutator (k : Type) [Field k] :
    (Polynomial.derivative : Module.End k k[X]) * xOp k -
      xOp k * Polynomial.derivative = 1 := by
  apply LinearMap.ext
  intro f
  change derivative (X * f) - X * derivative f = f
  simp [Polynomial.derivative_mul]

end OMA.P_mo_288475

open OMA.S_mo_288475 OMA.P_mo_288475 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_288475.main := by
  intro k _ _ p q hp hq hpq
  classical
  let x := xOp k
  let y : Module.End k k[X] := Polynomial.derivative
  obtain ⟨dp, hp'⟩ := exists_mem_wordSpan_pow x y hp
  obtain ⟨dq, hq'⟩ := exists_mem_wordSpan_pow x y hq
  have hx : x ∈ wordSpan (k := k) x y := Submodule.subset_span (by simp)
  let d := dp + dq + 1
  let n := (d + 1) ^ 2
  let W := orderedSpan (k := k) x y (d * n)
  let B (i : Fin (n + 1) × Fin (n + 1) × Fin (n + 1)) :=
    p ^ (i.2.1 : ℕ) * q ^ (i.2.2 : ℕ) * x ^ (i.1 : ℕ)
  have hB (i : Fin (n + 1) × Fin (n + 1) × Fin (n + 1)) : B i ∈ W := by
    have hpi : p ^ (i.2.1 : ℕ) ∈ wordSpan (k := k) x y ^ (dp * (i.2.1 : ℕ)) := by
      rw [pow_mul]
      exact Submodule.pow_mem_pow _ hp' _
    have hqi : q ^ (i.2.2 : ℕ) ∈ wordSpan (k := k) x y ^ (dq * (i.2.2 : ℕ)) := by
      rw [pow_mul]
      exact Submodule.pow_mem_pow _ hq' _
    have hxi := Submodule.pow_mem_pow _ hx (i.1 : ℕ)
    apply wordSpan_pow_le x y (derivative_commutator k) (d * n)
    have hlen : dp * (i.2.1 : ℕ) + dq * (i.2.2 : ℕ) + (i.1 : ℕ) ≤ d * n := by
      calc
        _ ≤ dp * n + dq * n + n :=
          Nat.add_le_add (Nat.add_le_add
            (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ i.2.1.isLt))
            (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ i.2.2.isLt)))
            (Nat.le_of_lt_succ i.1.isLt)
        _ = d * n := by dsimp only [d]; ring
    apply wordSpan_pow_mono x y hlen
    change B i ∈ wordSpan x y ^ (dp * (i.2.1 : ℕ) + dq * (i.2.2 : ℕ) + (i.1 : ℕ))
    rw [pow_add, pow_add]
    exact Submodule.mul_mem_mul (Submodule.mul_mem_mul hpi hqi) hxi
  have hdim : Module.finrank k W ≤ (d * n + 1) ^ 2 := by
    change (Set.range (orderedMonomial x y (n := d * n))).finrank k ≤ _
    simpa only [Fintype.card_prod, Fintype.card_fin, pow_two] using
      (finrank_range_le_card (R := k) (orderedMonomial x y (n := d * n)))
  have hsize : (d * n + 1) ^ 2 < (n + 1) ^ 3 := by
    calc
      _ ≤ ((d + 1) * n) ^ 2 := by
        have hn : 0 < n := by dsimp only [n]; positivity
        simpa only [Nat.add_mul d 1 n, one_mul] using
          Nat.pow_le_pow_left (Nat.add_le_add_left (Nat.succ_le_of_lt hn) (d * n)) 2
      _ = n ^ 3 := by dsimp only [n]; ring
      _ < _ := Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by decide)
  have hdep : ¬ LinearIndependent k B := by
    intro hind
    let : Module.Finite k W :=
      Module.Finite.span_of_finite k (Set.finite_range (orderedMonomial x y (n := d * n)))
    have hle : Submodule.span k (Set.range B) ≤ W :=
      Submodule.span_le.mpr (Set.range_subset_iff.mpr hB)
    have hcard := (finrank_span_eq_card hind).symm.le.trans (Submodule.finrank_mono hle)
    have hn : (n + 1) ^ 3 ≤ Module.finrank k W := by
      simpa only [Fintype.card_prod, Fintype.card_fin, pow_succ, pow_zero, one_mul, mul_assoc]
        using hcard
    exact (not_le_of_gt hsize) (hn.trans hdim)
  obtain ⟨c, hc, j, hj⟩ := Fintype.not_linearIndependent_iff.mp hdep
  let a (l : Fin (n + 1)) :=
    ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), c (l, i, j) • (p ^ (i : ℕ) * q ^ (j : ℕ))
  refine ⟨n, a, ?_, ?_, ?_⟩
  · intro l
    have hpT : p ∈ Algebra.adjoin k ({p, q} : Set _) := Algebra.subset_adjoin (by simp)
    have hqT : q ∈ Algebra.adjoin k ({p, q} : Set _) := Algebra.subset_adjoin (by simp)
    exact sum_mem fun i _ => sum_mem fun j _ =>
      Subalgebra.smul_mem _ (mul_mem (pow_mem hpT _) (pow_mem hqT _)) _
  · refine ⟨j.1, ?_⟩
    intro hz
    exact hj (ordered_relation p q hpq (n + 1) (n + 1) (fun i l => c (j.1, i, l)) hz j.2.1 j.2.2)
  · change ∑ l : Fin (n + 1), a l * x ^ (l : ℕ) = 0
    simpa only [B, a, Fintype.sum_prod_type, Finset.sum_mul, smul_mul_assoc] using hc
