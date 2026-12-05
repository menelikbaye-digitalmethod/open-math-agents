import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H2_R1_H1_R1

/-!
# Supplier-tree reduction to Mersenne-prime counts in S

For a fixed odd powerful core `c`, every simple prime `p ∈ S` dividing `2^a + 1`
is a root in the supplier forest `R x y := x ∈ S ∧ y ∈ S ∧ y ∣ 1 + x`, where every
vertex has in-degree at most one and every edge strictly decreases the value (`y < x`).

1. Core-exit budget: because the descendant trees `T_p` of distinct roots are pairwise
   disjoint and `∑ x ∈ S, (1 + x).factorization q ≤ c.factorization q` for every prime
   `q ∣ c`, at most `∑ q ∈ c.primeFactors, c.factorization q` roots `p` can reach a
   vertex whose successor shares a prime factor with `c`.
2. Pure-S branching and Mersenne leaves: for every remaining root `p` with
   `p % 120 ∈ {1, 73, 97}`, composite `(p + 1) / 2`, and no path hitting `3` or `5`,
   the odd half `(p + 1) / 2` is squarefree and composite, so `p` has at least two
   distinct children in `S`. Strict descent produces at least two distinct leaves in
   `T_p`, and each leaf `L` has no odd prime factor in `1 + L` and cannot equal `3`,
   forcing `L + 1 = 2^k` with `k ≥ 3` odd, hence `L % 120 ∈ {7, 31}`.
3. Double counting across disjoint trees reduces the problem to bounding Mersenne
   primes in `S` congruent to `7 mod 120` (`H1`) and `31 mod 120` (`H2`).
-/

-- Reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R3.H2.R1.H1.R1.H1.R1 of step Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R3.H2.R1.H1.R1.H1
-- Credit: @tarnhold

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H2_R1_H1_R1_H1_R1

open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H2_R1_H1_R1 (source_unique count_sources)

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → a % 4 = 1 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun p => (∃ k : ℕ, 3 ≤ k ∧ p + 1 = 2 ^ k) ∧ p % 120 = 7)).card ≤ K

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → a % 4 = 1 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun p => (∃ k : ℕ, 3 ≤ k ∧ p + 1 = 2 ^ k) ∧ p % 120 = 31)).card ≤ K

theorem row_budget_sum {a c V r : ℕ} {S : Finset ℕ} (hc : c ≠ 0) (hV : V ≠ 0)
    (hr : r.Prime) (hr2 : r ≠ 2) (hp : ∀ p ∈ S, p.Prime)
    (E : (2 ^ a + 1) * V * (∏ x ∈ S, (1 + x)) = 2 ^ (a + 1) * c * (∏ x ∈ S, x)) :
    (2 ^ a + 1).factorization r + ∑ x ∈ S, (1 + x).factorization r ≤
      c.factorization r + (if r ∈ S then 1 else 0) := by
  have hprod := Finset.prod_ne_zero_iff.mpr (fun p hpS => (hp p hpS).ne_zero)
  have z := congrArg (fun t : ℕ => t.factorization r) E
  have hA : 2 ^ a + 1 ≠ 0 := by positivity
  have hB : (2 : ℕ) ^ (a + 1) ≠ 0 := by positivity
  have hshift (x : ℕ) : 1 + x ≠ 0 := by omega
  have hprod' : (∏ x ∈ S, (1 + x)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun x _ => hshift x)
  rw [Nat.factorization_mul (mul_ne_zero hA hV) hprod', Finsupp.add_apply,
    Nat.factorization_mul hA hV, Finsupp.add_apply,
    Nat.factorization_mul (mul_ne_zero hB hc) hprod, Finsupp.add_apply,
    Nat.factorization_mul hB hc, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (fun h => hr2
      ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h))),
    zero_add, Nat.factorization_prod_apply (fun p hpS => (hp p hpS).ne_zero),
    Nat.factorization_prod_apply (fun p _ => hshift p)] at z
  have hsimple : (∑ p ∈ S, p.factorization r) = if r ∈ S then 1 else 0 := by
    rw [Finset.sum_congr rfl (fun p hpS => by rw [(hp p hpS).factorization, Finsupp.single_apply])]
    exact Finset.sum_ite_eq' S r (fun _ => 1)
  omega

theorem edge_lt {S : Finset ℕ} (h3 : ∀ x ∈ S, 3 ≤ x) (hp : ∀ x ∈ S, x.Prime)
    {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S) (hdvd : y ∣ 1 + x) : y < x := by
  have hx3 := h3 x hx
  have hy3 := h3 y hy
  have hxodd : Odd x := (hp x hx).odd_of_ne_two (by omega)
  have hyodd : Odd y := (hp y hy).odd_of_ne_two (by omega)
  have h2 : 2 ∣ 1 + x := by
    obtain ⟨k, hk⟩ := hxodd
    exact ⟨k + 1, by omega⟩
  have hcop : Nat.Coprime 2 y := Nat.coprime_two_left.mpr hyodd
  have h2y : 2 * y ∣ 1 + x := hcop.mul_dvd_of_dvd_of_dvd h2 hdvd
  have hle : 2 * y ≤ 1 + x := Nat.le_of_dvd (by omega) h2y
  omega

theorem path_le {R : ℕ → ℕ → Prop} (hdec : ∀ x y, R x y → y < x)
    {x y : ℕ} (h : Relation.ReflTransGen R x y) : y ≤ x := by
  induction h with
  | refl => exact le_refl _
  | tail _ e ih => exact le_trans (le_of_lt (hdec _ _ e)) ih

theorem exists_leaf {R : ℕ → ℕ → Prop} (hdec : ∀ x y, R x y → y < x) (x : ℕ) :
    ∃ L, Relation.ReflTransGen R x L ∧ ∀ y, ¬ R L y := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases h : ∃ y, R x y
    · obtain ⟨y, hxy⟩ := h
      obtain ⟨L, hyL, hleaf⟩ := ih y (hdec x y hxy)
      exact ⟨L, Relation.ReflTransGen.head hxy hyL, hleaf⟩
    · exact ⟨x, Relation.ReflTransGen.refl, fun y hy => h ⟨y, hy⟩⟩

theorem path_comparable {R : ℕ → ℕ → Prop}
    (unique : ∀ ⦃x y z⦄, R x z → R y z → x = y)
    {a b z : ℕ} (ha : Relation.ReflTransGen R a z) (hb : Relation.ReflTransGen R b z) :
    Relation.ReflTransGen R a b ∨ Relation.ReflTransGen R b a := by
  induction ha generalizing b with
  | refl => exact Or.inr hb
  | tail ha' e1 ih =>
    cases hb with
    | refl => exact Or.inl (ha'.tail e1)
    | tail hb' e2 =>
      have eq := unique e1 e2
      subst eq
      exact ih hb'

theorem distinct_leaves {R : ℕ → ℕ → Prop}
    (unique : ∀ ⦃x y z⦄, R x z → R y z → x = y)
    (hdec : ∀ x y, R x y → y < x)
    {p q1 q2 L1 L2 : ℕ} (hq1 : R p q1) (hq2 : R p q2) (hne : q1 ≠ q2)
    (h1 : Relation.ReflTransGen R q1 L1) (h2 : Relation.ReflTransGen R q2 L2) :
    L1 ≠ L2 := by
  intro heq
  subst heq
  rcases path_comparable unique h1 h2 with h12 | h21
  · cases h12 with
    | refl => exact hne rfl
    | tail h' e =>
      have hpx : p = _ := unique hq2 e
      rw [← hpx] at h'
      have hle := path_le hdec h'
      have hlt := hdec p q1 hq1
      omega
  · cases h21 with
    | refl => exact hne rfl
    | tail h' e =>
      have hpx : p = _ := unique hq1 e
      rw [← hpx] at h'
      have hle := path_le hdec h'
      have hlt := hdec p q2 hq2
      omega

theorem pow_two_mod_120_three (m : ℕ) : 2 ^ (3 + 4 * m) % 120 = 8 := by
  induction m with
  | zero => decide
  | succ m ih =>
    have h : 3 + 4 * (m + 1) = (3 + 4 * m) + 4 := by omega
    rw [h, pow_add, Nat.mul_mod, ih]
    decide

theorem pow_two_mod_120_five (m : ℕ) : 2 ^ (5 + 4 * m) % 120 = 32 := by
  induction m with
  | zero => decide
  | succ m ih =>
    have h : 5 + 4 * (m + 1) = (5 + 4 * m) + 4 := by omega
    rw [h, pow_add, Nat.mul_mod, ih]
    decide

theorem pow_four_mod_three (m : ℕ) : 4 ^ m % 3 = 1 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [pow_succ, Nat.mul_mod, ih]

theorem mersenne_mod_120 {L k : ℕ} (hLp : L.Prime) (hk3 : 3 ≤ k) (hpow : L + 1 = 2 ^ k) :
    L % 120 = 7 ∨ L % 120 = 31 := by
  have hkodd : k % 2 = 1 := by
    by_contra hev
    have hke : k % 2 = 0 := by omega
    let m := k / 2
    have hkm : k = 2 * m := by omega
    have h4 : 2 ^ k = 4 ^ m := by rw [hkm, pow_mul]; norm_num
    have hmod3 : 2 ^ k % 3 = 1 := by rw [h4]; exact pow_four_mod_three m
    have hL3 : 3 ∣ L := by omega
    have hLeq : L = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hLp).mp hL3).symm
    have hbig : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk3
    omega
  by_cases hmod4 : k % 4 = 3
  · left
    have hkm : k = 3 + 4 * (k / 4) := by omega
    have h2 : 2 ^ k % 120 = 8 := by rw [hkm]; exact pow_two_mod_120_three (k / 4)
    omega
  · right
    have hmod4' : k % 4 = 1 := by omega
    have hk5 : 5 ≤ k := by omega
    have hkm : k = 5 + 4 * ((k - 5) / 4) := by omega
    have h2 : 2 ^ k % 120 = 32 := by rw [hkm]; exact pow_two_mod_120_five ((k - 5) / 4)
    omega

theorem dvd_core_or_mem_S {a c V q : ℕ} {S : Finset ℕ}
    (hp : ∀ x ∈ S, x.Prime)
    (E : (2 ^ a + 1) * V * (∏ x ∈ S, (1 + x)) = 2 ^ (a + 1) * c * (∏ x ∈ S, x))
    {x : ℕ} (hx : x ∈ S) (hq : q.Prime) (hq2 : q ≠ 2) (hdvd : q ∣ 1 + x) :
    q ∣ c ∨ q ∈ S := by
  have h1 : q ∣ ∏ y ∈ S, (1 + y) := hdvd.trans (Finset.dvd_prod_of_mem (fun y => 1 + y) hx)
  have h2 : q ∣ 2 ^ (a + 1) * c * (∏ y ∈ S, y) := by
    rw [← E]
    exact h1.trans (dvd_mul_left _ _)
  rcases hq.dvd_mul.mp h2 with h2c | hprod
  · rcases hq.dvd_mul.mp h2c with hpow | hc
    · exfalso
      exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hpow))
    · exact Or.inl hc
  · right
    obtain ⟨y, hyS, hqy⟩ := (hq.prime.dvd_finsetProd_iff (fun y => y)).mp hprod
    have hEq : q = y := (Nat.prime_dvd_prime_iff_eq hq (hp y hyS)).mp hqy
    exact hEq ▸ hyS

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H2_R1_H1_R1.H1 := by
  intro h1 h2 c hc hpow
  obtain ⟨K1, hK1⟩ := h1 c hc hpow
  obtain ⟨K2, hK2⟩ := h2 c hc hpow
  refine ⟨(∑ q ∈ c.primeFactors, c.factorization q) + (K1 + K2) / 2, ?_⟩
  intro a S b u ha ha4 hsc hsub hp hbal
  have hK1' := hK1 a S ha ha4 hsc hsub hp hbal
  have hK2' := hK2 a S ha ha4 hsc hsub hp hbal
  let V := ∏ r ∈ c.primeFactors, (1 + r ^ c.factorization r)
  have hV : V ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => by omega)
  have hc0 : c ≠ 0 := hc.pos.ne'
  have E : (2 ^ a + 1) * V * (∏ x ∈ S, (1 + x)) = 2 ^ (a + 1) * c * (∏ x ∈ S, x) := by
    have h := hbal
    dsimp [b, u] at h
    rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.sigma_power_two_times (by omega) hc] at h
    simpa only [V, pow_succ, mul_assoc, mul_comm, mul_left_comm] using h
  have h3s : ∀ x ∈ S, 3 ≤ x := fun x hx => (Finset.mem_Icc.mp (hsub hx)).1
  have hprimeS : ∀ x ∈ S, x.Prime := fun x hx => (hp x hx).1
  let R (x y : ℕ) := x ∈ S ∧ y ∈ S ∧ y ∣ 1 + x
  let P (p : ℕ) := p ∈ S ∧ p ∣ 2 ^ a + 1
  have hdec : ∀ x y, R x y → y < x := fun x y h => edge_lt h3s hprimeS h.1 h.2.1 h.2.2
  have row := fun {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) =>
    row_budget_sum hc0 hV hr hr2 hprimeS E
  have zeroCore : ∀ r ∈ S, c.factorization r = 0 := fun r hr =>
    Nat.factorization_eq_zero_of_not_dvd (fun h => (hp r hr).2 (dvd_mul_of_dvd_right h _))
  have simple : ∀ r ∈ S, (2 ^ a + 1).factorization r + ∑ x ∈ S, (1 + x).factorization r ≤ 1 := by
    intro r hr
    simpa [zeroCore r hr, hr] using row (hp r hr).1 (by have := h3s r hr; omega)
  have unique : ∀ ⦃x y z⦄, R x z → R y z → x = y := by
    intro x y z hx hy
    by_contra ne
    have h1x : 1 ≤ (1 + x).factorization z :=
      (hp z hx.2.1).1.factorization_pos_of_dvd (by omega) hx.2.2
    have h1y : 1 ≤ (1 + y).factorization z :=
      (hp z hx.2.1).1.factorization_pos_of_dvd (by omega) hy.2.2
    have hsub2 : ({x, y} : Finset ℕ) ⊆ S :=
      Finset.insert_subset hx.1 (Finset.singleton_subset_iff.mpr hy.1)
    have hsum := Finset.sum_le_sum_of_subset (f := fun t => (1 + t).factorization z) hsub2
    rw [Finset.sum_pair ne] at hsum
    have := simple z hx.2.1
    omega
  have root : ∀ ⦃x y⦄, P y → ¬ R x y := by
    intro x y hy edge
    have h1A := (hp y hy.1).1.factorization_pos_of_dvd (by positivity : 2 ^ a + 1 ≠ 0) hy.2
    have h1x := (hp y hy.1).1.factorization_pos_of_dvd (by omega) edge.2.2
    have hmem : (1 + x).factorization y ≤ ∑ t ∈ S, (1 + t).factorization y :=
      Finset.single_le_sum (f := fun t => (1 + t).factorization y) (fun _ _ => Nat.zero_le _) edge.1
    have := simple y hy.1
    omega
  let C := S.filter (fun p => p ∣ 2 ^ a + 1 ∧ (p % 120 = 1 ∨ p % 120 = 73 ∨ p % 120 = 97) ∧
    ¬ ((p + 1) / 2).Prime ∧ ¬ (∃ x ∈ S, Relation.ReflTransGen R p x ∧ (3 ∣ 1 + x ∨ 5 ∣ 1 + x)))
  change C.card ≤ (∑ q ∈ c.primeFactors, c.factorization q) + (K1 + K2) / 2
  let reachesCore (p : ℕ) := ∃ x ∈ S, Relation.ReflTransGen R p x ∧ ∃ q ∈ c.primeFactors, q ∣ 1 + x
  let Ccore := C.filter reachesCore
  let Cpure := C.filter (fun p => ¬ reachesCore p)
  have hsplit : C.card = Ccore.card + Cpure.card := by
    have hdisj : Disjoint Ccore Cpure :=
      Finset.disjoint_filter.mpr fun _ _ h hn => hn h
    have hunion : Ccore ∪ Cpure = C := by
      ext x
      simp only [Finset.mem_union, Ccore, Cpure, Finset.mem_filter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        by_cases h : reachesCore x
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, h⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  -- Step 1: Bound Ccore.card ≤ ∑ q ∈ c.primeFactors, c.factorization q
  let Dcore := S.filter (fun x => ∃ q ∈ c.primeFactors, q ∣ 1 + x)
  have hCcore_le_Dcore : Ccore.card ≤ Dcore.card := by
    apply count_sources unique root
    intro p hpC
    obtain ⟨hpC', x, hxS, hpath, q, hqc, hqx⟩ := Finset.mem_filter.mp hpC
    obtain ⟨hpS, hpA, _, _, _⟩ := Finset.mem_filter.mp hpC'
    exact ⟨⟨hpS, hpA⟩, x, Finset.mem_filter.mpr ⟨hxS, q, hqc, hqx⟩, hpath⟩
  have hDcore_le : Dcore.card ≤ ∑ q ∈ c.primeFactors, c.factorization q := by
    have h1 : Dcore.card ≤ ∑ x ∈ Dcore, ∑ q ∈ c.primeFactors, (1 + x).factorization q := by
      rw [Finset.card_eq_sum_ones]
      apply Finset.sum_le_sum
      intro x hx
      obtain ⟨_, q, hqc, hqx⟩ := Finset.mem_filter.mp hx
      have hpos : 1 ≤ (1 + x).factorization q :=
        (Nat.prime_of_mem_primeFactors hqc).factorization_pos_of_dvd (by omega) hqx
      exact hpos.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hqc)
    have h2 : ∑ x ∈ Dcore, ∑ q ∈ c.primeFactors, (1 + x).factorization q ≤
        ∑ q ∈ c.primeFactors, ∑ x ∈ S, (1 + x).factorization q := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun q _ =>
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ S)
    have h3 : ∑ q ∈ c.primeFactors, ∑ x ∈ S, (1 + x).factorization q ≤
        ∑ q ∈ c.primeFactors, c.factorization q := by
      apply Finset.sum_le_sum
      intro q hqc
      have hqp := Nat.prime_of_mem_primeFactors hqc
      have hqd := Nat.dvd_of_mem_primeFactors hqc
      have hq2 : q ≠ 2 := hc.ne_two_of_dvd_nat hqd
      have hqnotS : q ∉ S := fun hqS => (hp q hqS).2 (dvd_mul_of_dvd_right hqd _)
      have hrb := row hqp hq2
      rw [if_neg hqnotS] at hrb
      omega
    exact h1.trans (h2.trans h3)
  have hCcore : Ccore.card ≤ ∑ q ∈ c.primeFactors, c.factorization q :=
    hCcore_le_Dcore.trans hDcore_le
  -- Step 2: Every p ∈ Cpure has two distinct Mersenne leaves in M7 ∪ M31
  let M7 := S.filter (fun p => (∃ k : ℕ, 3 ≤ k ∧ p + 1 = 2 ^ k) ∧ p % 120 = 7)
  let M31 := S.filter (fun p => (∃ k : ℕ, 3 ≤ k ∧ p + 1 = 2 ^ k) ∧ p % 120 = 31)
  let M := M7 ∪ M31
  have hpath_memS : ∀ {x y}, x ∈ S → Relation.ReflTransGen R x y → y ∈ S := by
    intro x y hx hpath
    induction hpath with
    | refl => exact hx
    | tail _ e _ => exact e.2.1
  have htwo_leaves : ∀ p ∈ Cpure,
      ∃ L1 ∈ M, ∃ L2 ∈ M, L1 ≠ L2 ∧ Relation.ReflTransGen R p L1 ∧ Relation.ReflTransGen R p L2 := by
    intro p hpPure
    obtain ⟨hpC, hnoCore⟩ := Finset.mem_filter.mp hpPure
    obtain ⟨hpS, hpA, hmod, hnotPrime, hnoHit⟩ := Finset.mem_filter.mp hpC
    have hpPrime := (hp p hpS).1
    have hp73 : 73 ≤ p := by
      have hp2 := hpPrime.two_le
      omega
    let m := (p + 1) / 2
    have hm2 : 2 * m = p + 1 := by dsimp [m]; omega
    have hmodd : m % 2 = 1 := by dsimp [m]; omega
    have hm1 : 1 < m := by dsimp [m]; omega
    have hm0 : m ≠ 0 := by omega
    have hm_dvd : m ∣ 1 + p := ⟨2, by omega⟩
    have hm_pf_in_S : ∀ q ∈ m.primeFactors, q ∈ S := by
      intro q hqm
      have hqp := Nat.prime_of_mem_primeFactors hqm
      have hqd := (Nat.dvd_of_mem_primeFactors hqm).trans hm_dvd
      have hq2 : q ≠ 2 := by
        intro h
        subst h
        have := Nat.dvd_of_mem_primeFactors hqm
        omega
      rcases dvd_core_or_mem_S hprimeS E hpS hqp hq2 hqd with hqc | hqS
      · exfalso
        exact hnoCore ⟨p, hpS, Relation.ReflTransGen.refl, q,
          Nat.mem_primeFactors.mpr ⟨hqp, hqc, hc0⟩, hqd⟩
      · exact hqS
    have hm_sf : ∀ q ∈ m.primeFactors, m.factorization q = 1 := by
      intro q hqm
      have hqp := Nat.prime_of_mem_primeFactors hqm
      have hqS := hm_pf_in_S q hqm
      have hpos : 1 ≤ m.factorization q :=
        hqp.factorization_pos_of_dvd hm0 (Nat.dvd_of_mem_primeFactors hqm)
      have hle1 : m.factorization q ≤ (1 + p).factorization q :=
        (Nat.factorization_le_iff_dvd hm0 (by omega)).mpr hm_dvd q
      have hle2 : (1 + p).factorization q ≤ ∑ x ∈ S, (1 + x).factorization q :=
        Finset.single_le_sum (f := fun x => (1 + x).factorization q) (fun _ _ => Nat.zero_le _) hpS
      have hsim := simple q hqS
      omega
    have hm_two : 1 < m.primeFactors.card := by
      by_contra hle
      have hne : m.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hm1
      have hcard1 : m.primeFactors.card = 1 := by
        have := hne.card_pos
        omega
      obtain ⟨q, hqeq⟩ := Finset.card_eq_one.mp hcard1
      have hqm : q ∈ m.primeFactors := by rw [hqeq]; exact Finset.mem_singleton_self q
      have hprod := Nat.prod_primeFactors_pow_factorization hm0
      rw [hqeq, Finset.prod_singleton, hm_sf q hqm, pow_one] at hprod
      change ¬ m.Prime at hnotPrime
      exact hnotPrime (hprod ▸ Nat.prime_of_mem_primeFactors hqm)
    obtain ⟨q1, hq1m, q2, hq2m, hqne⟩ := Finset.one_lt_card.mp hm_two
    have hq1S := hm_pf_in_S q1 hq1m
    have hq2S := hm_pf_in_S q2 hq2m
    have hRq1 : R p q1 := ⟨hpS, hq1S, (Nat.dvd_of_mem_primeFactors hq1m).trans hm_dvd⟩
    have hRq2 : R p q2 := ⟨hpS, hq2S, (Nat.dvd_of_mem_primeFactors hq2m).trans hm_dvd⟩
    obtain ⟨L1, hq1L1, hleaf1⟩ := exists_leaf hdec q1
    obtain ⟨L2, hq2L2, hleaf2⟩ := exists_leaf hdec q2
    have hLne : L1 ≠ L2 := distinct_leaves unique hdec hRq1 hRq2 hqne hq1L1 hq2L2
    have hpL1 : Relation.ReflTransGen R p L1 := Relation.ReflTransGen.head hRq1 hq1L1
    have hpL2 : Relation.ReflTransGen R p L2 := Relation.ReflTransGen.head hRq2 hq2L2
    have hleaf_in_M : ∀ L, Relation.ReflTransGen R p L → (∀ y, ¬ R L y) → L ∈ M := by
      intro L hpL hleaf
      have hLS : L ∈ S := hpath_memS hpS hpL
      have hLp : L.Prime := (hp L hLS).1
      have hL3 : 3 ≤ L := h3s L hLS
      have hLodd : Odd L := hLp.odd_of_ne_two (by omega)
      have hpf : (1 + L).primeFactors = {2} := by
        ext q
        simp only [Finset.mem_singleton, Nat.mem_primeFactors]
        constructor
        · rintro ⟨hqp, hqd, _⟩
          by_contra hq2
          rcases dvd_core_or_mem_S hprimeS E hLS hqp hq2 hqd with hqc | hqS
          · exact hnoCore ⟨L, hLS, hpL, q, Nat.mem_primeFactors.mpr ⟨hqp, hqc, hc0⟩, hqd⟩
          · exact hleaf q ⟨hLS, hqS, hqd⟩
        · rintro rfl
          refine ⟨Nat.prime_two, ?_, by omega⟩
          obtain ⟨t, ht⟩ := hLodd
          exact ⟨t + 1, by omega⟩
      let k := (1 + L).factorization 2
      have hpow : L + 1 = 2 ^ k := by
        have hprod := Nat.prod_primeFactors_pow_factorization (by omega : 1 + L ≠ 0)
        rw [hpf, Finset.prod_singleton] at hprod
        rw [Nat.add_comm L 1]
        exact hprod
      have hk3 : 3 ≤ k := by
        have h4 : 4 ≤ 2 ^ k := by omega
        have hk2 : 2 ≤ k := by
          by_contra hklt
          have h01 : k = 0 ∨ k = 1 := by omega
          rcases h01 with h0 | h1
          · rw [h0] at h4; norm_num at h4
          · rw [h1] at h4; norm_num at h4
        by_contra hklt3
        have hkeq : k = 2 := by omega
        have hL3eq : L = 3 := by rw [hkeq] at hpow; omega
        rw [hL3eq] at hpL
        cases hpL with
        | refl => omega
        | tail hpX hX3 =>
          exact hnoHit ⟨_, hX3.1, hpX, Or.inl hX3.2.2⟩
      rcases mersenne_mod_120 hLp hk3 hpow with hm7 | hm31
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hLS, ⟨k, hk3, hpow⟩, hm7⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hLS, ⟨k, hk3, hpow⟩, hm31⟩)
    exact ⟨L1, hleaf_in_M L1 hpL1 hleaf1, L2, hleaf_in_M L2 hpL2 hleaf2, hLne, hpL1, hpL2⟩
  -- Step 3: Double-count 2 * Cpure.card ≤ M.card ≤ K1 + K2
  have h2Cpure : 2 * Cpure.card ≤ M.card := by
    choose L1 hL1M L2 hL2M hLne hpL1 hpL2 using fun (x : Cpure) => htwo_leaves x.val x.property
    let g : Cpure × Bool → M := fun z =>
      match z.2 with
      | false => ⟨L1 z.1, hL1M z.1⟩
      | true => ⟨L2 z.1, hL2M z.1⟩
    have hg_inj : Function.Injective g := by
      rintro ⟨p, b1⟩ ⟨q, b2⟩ heq
      have hval : (g (p, b1)).val = (g (q, b2)).val := congrArg Subtype.val heq
      have hpP : P p.val := by
        have hm := (Finset.mem_filter.mp (Finset.mem_filter.mp p.property).1)
        exact ⟨hm.1, hm.2.1⟩
      have hqP : P q.val := by
        have hm := (Finset.mem_filter.mp (Finset.mem_filter.mp q.property).1)
        exact ⟨hm.1, hm.2.1⟩
      have hp_path : Relation.ReflTransGen R p.val (g (p, b1)).val := by
        cases b1
        · exact hpL1 p
        · exact hpL2 p
      have hq_path : Relation.ReflTransGen R q.val (g (p, b1)).val := by
        rw [hval]
        cases b2
        · exact hpL1 q
        · exact hpL2 q
      have hpq_val : p.val = q.val := source_unique unique root hpP hqP hp_path hq_path
      have hpq : p = q := Subtype.ext hpq_val
      subst hpq
      cases b1 <;> cases b2
      · rfl
      · exfalso; exact hLne p hval
      · exfalso; exact hLne p hval.symm
      · rfl
    have hcard := Fintype.card_le_of_injective g hg_inj
    simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool] at hcard
    omega
  have hM_le : M.card ≤ K1 + K2 :=
    (Finset.card_union_le M7 M31).trans (Nat.add_le_add hK1' hK2')
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R3_H2_R1_H1_R1_H1_R1
