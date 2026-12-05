import OMAReductions.R_Arxiv_2607_08366_min_modulus_R1_H1_R2

-- Reduction Arxiv.2607.08366.min_modulus.R1.H1.R2.H1.R2 of step Arxiv.2607.08366.min_modulus.R1.H1.R2.H1
-- Credit: @jeongminl. Copied with credit from reduction Arxiv.2607.08366.min_modulus.R1.H1.R2
-- (@alireza-karimi, pull request #51229): the basic validity lemmas, the L-clique classification,
-- the U-gap theorem and U_ord_even, unchanged. The level-five bound for U = 0 below adapts the proof
-- of bound_U_eq_zero from the same file.

/-!
# The level-five bound `|5A| ≥ b_5` for `n = 9, 10`, except for sets with many collisions

The target says that every valid set `A` of `n = 9` or `n = 10` residues modulo an odd `N` has
`|5A| ≥ b_5 = C(n,1) + C(n,2) + C(n,3) + C(n,4) + C(n,5)`.

Call an ordered pair `(z1, z2)` of distinct elements of `A` a `U`-pair if `2 (z1 - z2)` is not a
difference of two elements of `A`, and let `U` be the number of `U`-pairs. The merged reduction
`R1.H1.R2` proves the `U`-gap theorem: for `n ≥ 7`, either `U = 0` or `U ≥ n`. Since `U` is even,
`U ≥ 10` in the second case for both `n = 9` and `n = 10`.

Proved here.
* The case `U = 0`, for every `n ≥ 4`. The `L`-clique classification of `R1.H1.R2` shows that a
  translate `B` of `A` is closed under doubling. Then every nonempty subset `T` of `B` with at most
  five elements has its sum in `5B`: replace an element `y = 2 z` by `z, z` until the multiset has
  five elements. Distinct nonempty subsets of `B` have distinct sums. So `5B`, a translate of `5A`,
  has at least `b_5` elements. This is the case in which the bound is attained, by `{2^k - 1}`
  modulo `2^n - 1`.
* A Bonferroni count for every valid set (`bonferroni_five`). Let `M` be the 5-multisets from `A`
  with a repeated element, and `P` the number of ordered pairs of distinct 5-multisets from `A`
  with equal sums. The sums of the 5-subsets are `C(n,5)` distinct elements of `5A`, and no
  multiset in `M` has one of them as its sum. Each fibre of the sum map on `M`, of size `m`,
  satisfies `(m - 4) (m - 5) ≥ 0`, so `8 |M| ≤ 20 |sum(M)| + P`. With `|M| ≥ C(n+4,5) - C(n,5)`
  this gives `20 |5A| ≥ 20 C(n,5) + 8 (C(n+4,5) - C(n,5)) - P`. Hence `|5A| ≥ b_5` as soon as
  `P ≤ 4207` (`n = 9`) or `P ≤ 6319` (`n = 10`).

What remains, `H1` and `H2`: sets with `U ≥ 10` and more collisions than these thresholds. The
chain `{2^k - 1}` modulo `2^n - 1` (where `U = 0`) has `P = 4302` and `P = 6470`. Every valid set
with `U ≥ 1` found by computer search stays below the thresholds: by at least `441` for the 946
valid 9-sets of two-chain form (odd `N < 1200`) and the 654 of the form chain plus one element
(odd `N < 1024`), and by at least `619` for the 289 two-chain valid 10-sets (odd `N < 2100`).
So `H1` and `H2` would follow from upper bounds on `P` for `U ≥ 10`. One way to count `P`: split
each colliding pair into its common part and two multisets of disjoint support. The parts of size
3 are exactly the `L`-pairs, which gives `P = L C(n+1,2) + n c4 + c5`, where `L = n (n - 1) - U`
and `c4`, `c5` count the colliding pairs of size 4 and 5 with disjoint supports. This identity is
not used in the proof.
-/

namespace OMA.R_Arxiv_2607_08366_min_modulus_R1_H1_R2_H1_R2

open Finset Arxiv.«2607.08366»
open scoped Pointwise

/-- Valid 9-sets modulo an odd `N` with at least ten `U`-pairs and more than `4207` ordered pairs
of distinct 5-multisets with equal sums have `|5A| ≥ 381`. -/
def H1 : Prop :=
  ∀ N : ℕ, N % 2 = 1 → ∀ A : Finset (ZMod N), #A = 9 → IsValidMod A →
    10 ≤ #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) →
    4207 < #((A.sym 5).offDiag.filter fun p : Sym (ZMod N) 5 × Sym (ZMod N) 5 =>
      (p.1 : Multiset (ZMod N)).sum = (p.2 : Multiset (ZMod N)).sum) →
    381 ≤ #(A + A + A + A + A)

/-- Valid 10-sets modulo an odd `N` with at least ten `U`-pairs and more than `6319` ordered pairs
of distinct 5-multisets with equal sums have `|5A| ≥ 637`. -/
def H2 : Prop :=
  ∀ N : ℕ, N % 2 = 1 → ∀ A : Finset (ZMod N), #A = 10 → IsValidMod A →
    10 ≤ #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) →
    6319 < #((A.sym 5).offDiag.filter fun p : Sym (ZMod N) 5 × Sym (ZMod N) 5 =>
      (p.1 : Multiset (ZMod N)).sum = (p.2 : Multiset (ZMod N)).sum) →
    637 ≤ #(A + A + A + A + A)

section

/-! ### Section 1: Core odd-modulus and `IsValidMod` lemmas -/

private lemma mul_two_inj {N : ℕ} (hodd : N % 2 = 1) :
    Function.Injective (fun x : ZMod N => (2 : ZMod N) * x) := by
  have hcop : Nat.Coprime 2 N := by
    rw [Nat.coprime_comm]
    exact Nat.Coprime.symm (by rw [Nat.coprime_two_left]; exact Nat.odd_iff.2 hodd)
  have hu : IsUnit (2 : ZMod N) := (ZMod.isUnit_iff_coprime 2 N).2 hcop
  intro x y hxy
  exact hu.mul_left_cancel hxy

private lemma mul_two_cancel {N : ℕ} (hodd : N % 2 = 1) {x y : ZMod N}
    (h : 2 * x = 2 * y) : x = y :=
  mul_two_inj hodd h

private lemma add_self_cancel {N : ℕ} (hodd : N % 2 = 1) {x y : ZMod N}
    (h : x + x = y + y) : x = y :=
  mul_two_cancel hodd (by linear_combination h)

private lemma finset_val_sum {α : Type*} [AddCommMonoid α] (s : Finset α) :
    s.val.sum = ∑ x ∈ s, x :=
  Finset.sum_val s

/-- Master forbidden-relation lemma: if a multiset `P` supported on `A` and a finset `Q ⊆ A`
have the same cardinality and the same sum in `ZMod N`, then `P = Q.val`. -/
private lemma multiset_eq_of_valid {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    (P : Multiset (ZMod N)) (hP : ∀ x ∈ P, x ∈ A)
    (Q : Finset (ZMod N)) (hQ : Q ⊆ A)
    (hcard : P.card = #Q) (hsum : P.sum = ∑ x ∈ Q, x) :
    P = Q.val := by
  classical
  let m : ZMod N → ℕ := fun x => 1 + P.count x - (if x ∈ Q then 1 else 0)
  have hle : ∀ x, (if x ∈ Q then 1 else 0) ≤ 1 + P.count x := fun x => by split_ifs <;> omega
  have hsum_count : ∑ x ∈ A, P.count x = P.card := by
    rw [← Multiset.toFinset_sum_count_eq P]
    symm
    apply Finset.sum_subset
    · intro x hx
      exact hP x (Multiset.mem_toFinset.1 hx)
    · intro x _ hx
      exact Multiset.count_eq_zero.2 (fun h => hx (Multiset.mem_toFinset.2 h))
  have hsum_ind : ∑ x ∈ A, (if x ∈ Q then (1 : ℕ) else 0) = #Q := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hQ]
    simp
  have hm_card : ∑ x ∈ A, m x = #A := by
    have h1 : ∑ x ∈ A, (m x + (if x ∈ Q then 1 else 0)) = ∑ x ∈ A, (1 + P.count x) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [m]
      have := hle x
      omega
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum_ind, hsum_count,
      Finset.sum_const, smul_eq_mul, mul_one] at h1
    omega
  have hsum_P_mul : ∑ x ∈ A, (P.count x : ZMod N) * x = P.sum := by
    have h1 : ∑ x ∈ P.toFinset, (P.count x : ZMod N) * x = P.sum := by
      simpa [nsmul_eq_mul] using (Finset.sum_multiset_count P).symm
    rw [← h1]
    symm
    apply Finset.sum_subset
    · intro x hx; exact hP x (Multiset.mem_toFinset.1 hx)
    · intro x _ hx
      rw [Multiset.count_eq_zero.2 (fun h => hx (Multiset.mem_toFinset.2 h))]
      simp
  have hsum_Q_mul : ∑ x ∈ A, ((if x ∈ Q then (1 : ℕ) else 0 : ℕ) : ZMod N) * x = ∑ x ∈ Q, x := by
    have : ∀ x ∈ A, ((if x ∈ Q then (1 : ℕ) else 0 : ℕ) : ZMod N) * x =
        if x ∈ Q then x else 0 := fun x _ => by split_ifs <;> simp
    rw [Finset.sum_congr rfl this, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.2 hQ]
  have hm_sum : ∑ x ∈ A, (m x : ZMod N) * x = ∑ x ∈ A, x := by
    have h1 : ∀ x ∈ A, (m x : ZMod N) * x + ((if x ∈ Q then (1 : ℕ) else 0 : ℕ) : ZMod N) * x =
        x + (P.count x : ZMod N) * x := by
      intro x _
      have hx : m x + (if x ∈ Q then 1 else 0) = 1 + P.count x := by
        dsimp only [m]; have := hle x; omega
      have hx' : ((m x : ZMod N) + ((if x ∈ Q then (1 : ℕ) else 0 : ℕ) : ZMod N)) =
          1 + (P.count x : ZMod N) := by
        have hcast := congrArg (Nat.cast (R := ZMod N)) hx
        simpa using hcast
      linear_combination x * hx'
    have h2 : ∑ x ∈ A, (m x : ZMod N) * x +
        ∑ x ∈ A, ((if x ∈ Q then (1 : ℕ) else 0 : ℕ) : ZMod N) * x =
        ∑ x ∈ A, x + ∑ x ∈ A, (P.count x : ZMod N) * x := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl h1
    rw [hsum_Q_mul, hsum_P_mul, hsum] at h2
    linear_combination h2
  have hm1 := hv m hm_card hm_sum
  ext x
  by_cases hxA : x ∈ A
  · have hmx := hm1 x hxA
    dsimp only [m] at hmx
    by_cases hxQ : x ∈ Q
    · rw [if_pos hxQ] at hmx
      rw [Multiset.count_eq_one_of_mem Q.nodup hxQ]
      omega
    · rw [if_neg hxQ] at hmx
      rw [Multiset.count_eq_zero.2 hxQ]
      omega
  · have h1 : P.count x = 0 := Multiset.count_eq_zero.2 (fun h => hxA (hP x h))
    have h2 : Q.val.count x = 0 := Multiset.count_eq_zero.2 (fun h => hxA (hQ h))
    rw [h1, h2]

/-- Sidon + No-3-AP combined: if `a + b = c + d` in `A` with `c ≠ d`, then `{a, b} = {c, d}`. -/
private lemma sidon_of_valid {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    {a b c d : ZMod N} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hcd : c ≠ d) (heq : a + b = c + d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  classical
  have hP : ∀ x ∈ ({a, b} : Multiset (ZMod N)), x ∈ A := by
    intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
  have hQ : ({c, d} : Finset (ZMod N)) ⊆ A := by
    intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
  have hcard : ({a, b} : Multiset (ZMod N)).card = #({c, d} : Finset (ZMod N)) := by
    rw [Finset.card_pair hcd]; simp
  have hsum : ({a, b} : Multiset (ZMod N)).sum = ∑ x ∈ ({c, d} : Finset (ZMod N)), x := by
    rw [Finset.sum_pair hcd]; simp [heq]
  have hmeq := multiset_eq_of_valid hv {a, b} hP {c, d} hQ hcard hsum
  have hmem_a : a ∈ ({c, d} : Finset (ZMod N)).val := by
    rw [← hmeq]; simp
  have hmem_b : b ∈ ({c, d} : Finset (ZMod N)).val := by
    rw [← hmeq]; simp
  have hca : a = c ∨ a = d := by simpa using hmem_a
  have hcb : b = c ∨ b = d := by simpa using hmem_b
  rcases hca with rfl | rfl
  · left; exact ⟨rfl, by linear_combination heq⟩
  · right; exact ⟨rfl, by linear_combination heq⟩

/-- No 3-AP: `a + b = 2 * c` with `a, b, c ∈ A` forces `a = c ∧ b = c`. -/
private lemma no_3ap_of_valid_odd {N : ℕ} (hodd : N % 2 = 1) {A : Finset (ZMod N)}
    (hv : IsValidMod A) {a b c : ZMod N} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (heq : a + b = 2 * c) : a = c ∧ b = c := by
  by_cases hab : a = b
  · subst hab
    have h : a = c := mul_two_cancel hodd (by linear_combination heq)
    exact ⟨h, h⟩
  · exfalso
    have h := sidon_of_valid hv hc hc ha hb hab (by linear_combination -heq)
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hab (by rw [← h1, ← h2])

/-- Distinctness of pair differences in a valid odd set. -/
private lemma diff_inj_of_valid {N : ℕ} (hodd : N % 2 = 1) {A : Finset (ZMod N)}
    (hv : IsValidMod A) {a b c d : ZMod N} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hab : a ≠ b) (heq : a - b = c - d) : a = c ∧ b = d := by
  have hsum : a + d = c + b := by linear_combination heq
  by_cases hcb : c = b
  · subst hcb
    have h3 := no_3ap_of_valid_odd hodd hv ha hd hc (by linear_combination hsum)
    exact absurd h3.1 hab
  · rcases sidon_of_valid hv ha hd hc hb hcb hsum with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact ⟨h1, h2.symm⟩
    · exact absurd h1 hab

/-- No `2 * x + y = u + v + w` when `u, v, w` are distinct elements of `A`. -/
private lemma no_two_plus_one_eq_three {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    {x y u v w : ZMod N} (hx : x ∈ A) (hy : y ∈ A) (hu : u ∈ A) (hv' : v ∈ A) (hw : w ∈ A)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (heq : 2 * x + y = u + v + w) : False := by
  classical
  let P : Multiset (ZMod N) := {x, x, y}
  let Q : Finset (ZMod N) := {u, v, w}
  have hP : ∀ z ∈ P, z ∈ A := by
    intro z hz; simp [P] at hz; rcases hz with rfl | rfl | rfl <;> assumption
  have hQ : Q ⊆ A := by
    intro z hz; simp [Q] at hz; rcases hz with rfl | rfl | rfl <;> assumption
  have hQcard : #Q = 3 := by
    simp [Q, Finset.card_insert_of_notMem, huv, huw, hvw]
  have hQsum : ∑ z ∈ Q, z = u + v + w := by
    simp [Q, Finset.sum_insert, huv, huw, hvw]; ring
  have hPcard : P.card = #Q := by rw [hQcard]; simp [P]
  have hPsum : P.sum = ∑ z ∈ Q, z := by rw [hQsum]; simp [P]; linear_combination heq
  have hmeq := multiset_eq_of_valid hv P hP Q hQ hPcard hPsum
  have hcnt : P.count x = Q.val.count x := by rw [hmeq]
  have h1 : 2 ≤ P.count x := by
    simp [P]
  have h2 : Q.val.count x ≤ 1 := Multiset.nodup_iff_count_le_one.1 Q.nodup x
  omega

/-- No `4 * x = a + b + c + d` when `a, b, c, d` are 4 distinct elements of `A`. -/
private lemma no_four_eq_four_distinct {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    {x a b c d : ZMod N} (hx : x ∈ A) (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (heq : 4 * x = a + b + c + d) : False := by
  classical
  let P : Multiset (ZMod N) := {x, x, x, x}
  let Q : Finset (ZMod N) := {a, b, c, d}
  have hP : ∀ z ∈ P, z ∈ A := by
    intro z hz; simp [P] at hz; rcases hz with rfl; exact hx
  have hQ : Q ⊆ A := by
    intro z hz; simp [Q] at hz; rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have hQcard : #Q = 4 := by
    simp [Q, Finset.card_insert_of_notMem, hab, hac, had, hbc, hbd, hcd]
  have hQsum : ∑ z ∈ Q, z = a + b + c + d := by
    simp [Q, Finset.sum_insert, hab, hac, had, hbc, hbd, hcd]; ring
  have hPcard : P.card = #Q := by rw [hQcard]; simp [P]
  have hPsum : P.sum = ∑ z ∈ Q, z := by rw [hQsum]; simp [P]; linear_combination heq
  have hmeq := multiset_eq_of_valid hv P hP Q hQ hPcard hPsum
  have hcnt : P.count x = Q.val.count x := by rw [hmeq]
  have h1 : 4 ≤ P.count x := by simp [P]
  have h2 : Q.val.count x ≤ 1 := Multiset.nodup_iff_count_le_one.1 Q.nodup x
  omega

/-- Distinct `k`-subset sums of a valid set `A`: `#((A.powersetCard k).image sum) = (#A).choose k`. -/
private lemma subset_sum_inj {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A) (k : ℕ) :
    Set.InjOn (fun S : Finset (ZMod N) => ∑ x ∈ S, x) (A.powersetCard k : Set (Finset (ZMod N))) := by
  intro S hS T hT hsum
  rw [Finset.mem_coe, Finset.mem_powersetCard] at hS hT
  have hmeq := multiset_eq_of_valid hv S.val (fun x hx => hS.1 hx) T hT.1
    (by rw [Finset.card_val, hS.2, hT.2]) (by simpa using hsum)
  exact Finset.val_injective hmeq

private lemma card_powersetCard_sum {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A) (k : ℕ) :
    #((A.powersetCard k).image (fun S => ∑ x ∈ S, x)) = (#A).choose k := by
  rw [Finset.card_image_of_injOn (subset_sum_inj hv k), Finset.card_powersetCard]
private lemma pair_eq_of_mem_of_card_two {α : Type*} [DecidableEq α] {P : Finset α} {a : α}
    (hP : #P = 2) (ha : a ∈ P) : ∃ b, b ≠ a ∧ P = {a, b} := by
  obtain ⟨b, hb, hba⟩ := Finset.exists_mem_ne (by omega : 1 < #P) a
  refine ⟨b, hba, ?_⟩
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
  · rw [Finset.card_pair hba.symm, hP]

private lemma even_card_of_swap_inv {N : ℕ} [NeZero N] (S : Finset (ZMod N × ZMod N))
    (hinv : ∀ p ∈ S, p.swap ∈ S ∧ p.swap ≠ p) : Even #S := by
  classical
  let S1 := S.filter fun p => p.1.val < p.2.val
  let S2 := S.filter fun p => p.2.val < p.1.val
  have hdj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_filter.1 hp1).2
    have h2 := (Finset.mem_filter.1 hp2).2
    omega
  have hcov : S1 ∪ S2 = S := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, S1, S2]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hp
      have hne : p.1 ≠ p.2 := fun heq => (hinv p hp).2 (Prod.ext heq.symm heq)
      have hvne : p.1.val ≠ p.2.val := fun hv => hne (ZMod.val_injective N hv)
      rcases lt_or_gt_of_ne hvne with hlt | hgt
      · exact Or.inl ⟨hp, hlt⟩
      · exact Or.inr ⟨hp, hgt⟩
  have heq : S2 = S1.image Prod.swap := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_image, S1, S2]
    constructor
    · rintro ⟨hab, hlt⟩
      exact ⟨(b, a), ⟨(hinv (a, b) hab).1, hlt⟩, rfl⟩
    · rintro ⟨⟨x, y⟩, ⟨⟨hxy, hlt⟩, hsw⟩⟩
      rcases Prod.mk.inj hsw with ⟨rfl, rfl⟩
      exact ⟨(hinv (x, y) hxy).1, hlt⟩
  have hcard : #S2 = #S1 := by
    rw [heq, Finset.card_image_of_injective S1 Prod.swap_injective]
  refine ⟨#S1, ?_⟩
  rw [← hcov, Finset.card_union_of_disjoint hdj, hcard]
/-! ### Section 5: `L`-Triangle, `L`-Clique Classification, and `U = 0 ⇒ 2^n ≤ N + 1` -/

private lemma eps_cancel {N : ℕ} {ε x y : ZMod N} (hε : ε = 1 ∨ ε = -1)
    (h : ε * x = ε * y) : x = y := by
  rcases hε with rfl | rfl
  · simpa using h
  · linear_combination -h

private lemma mul_two_eps_cancel {N : ℕ} (hodd : N % 2 = 1) {ε x y : ZMod N}
    (hε : ε = 1 ∨ ε = -1) (h : 2 * ε * x = 2 * ε * y) : x = y := by
  apply eps_cancel hε
  apply mul_two_cancel hodd
  linear_combination h

private lemma isLEdge_symm {N : ℕ} {A : Finset (ZMod N)} {x y : ZMod N}
    (h : ∃ u ∈ A, ∃ v ∈ A, 2 * (x - y) = u - v) :
    ∃ u ∈ A, ∃ v ∈ A, 2 * (y - x) = u - v := by
  rcases h with ⟨u, hu, v, hv, heq⟩
  exact ⟨v, hv, u, hu, by linear_combination -heq⟩

private lemma isLEdge_eps {N : ℕ} {A : Finset (ZMod N)} {ε x y : ZMod N}
    (hε : ε = 1 ∨ ε = -1) (h : ∃ u ∈ A, ∃ v ∈ A, 2 * (x - y) = u - v) :
    ∃ u ∈ A, ∃ v ∈ A, 2 * ε * (x - y) = u - v := by
  rcases h with ⟨u, hu, v, hv, heq⟩
  rcases hε with rfl | rfl
  · exact ⟨u, hu, v, hv, by linear_combination heq⟩
  · exact ⟨v, hv, u, hu, by linear_combination -heq⟩

/-- The exact 8-way classification of an `L`-triangle `{x, y, w}` with respect to a fixed
edge representation `2 * ε * (x - y) = ex - ey`. -/
private lemma L_triangle_outcomes {N : ℕ} (hodd : N % 2 = 1) {A : Finset (ZMod N)}
    (hv : IsValidMod A) {ε : ZMod N} (hε : ε = 1 ∨ ε = -1)
    {x y w ex ey ux vx uy vy : ZMod N}
    (hx : x ∈ A) (hy : y ∈ A) (hw : w ∈ A)
    (hex : ex ∈ A) (hey : ey ∈ A) (hux : ux ∈ A) (hvx : vx ∈ A) (huy : uy ∈ A) (hvy : vy ∈ A)
    (hxy : x ≠ y) (hxw : x ≠ w) (hyw : y ≠ w)
    (hexy : 2 * ε * (x - y) = ex - ey)
    (hewx : 2 * ε * (w - x) = ux - vx)
    (hewy : 2 * ε * (w - y) = uy - vy) :
    (ux = ex + 2 * ε * (w - x) ∧ uy = ex + 2 * ε * (w - x)) ∨
    (ux = ey ∧ uy = ex) ∨
    (ux = ex ∧ uy = ey) ∨
    (ux = ey + 2 * ε * (w - x) ∧ uy = ex + 2 * ε * (w - y)) ∨
    (ux = ey + 2 * ε * (w - x) ∧ uy = ey + 2 * ε * (w - x) + 2 * ε * (w - y)) ∨
    (ux = ey - 2 * ε * (w - y) ∧ uy = ey) ∨
    (ux = ex ∧ uy = ex - 2 * ε * (w - x)) ∨
    (ux = ex + 2 * ε * (w - y) + 2 * ε * (w - x) ∧ uy = ex + 2 * ε * (w - y)) := by
  classical
  have hsum : ux + vy + ex = vx + uy + ey := by linear_combination -(hewx - hewy + hexy)
  have hux_vx : ux ≠ vx := fun h => hxw.symm (mul_two_eps_cancel hodd hε (by linear_combination hewx + h))
  have huy_vy : uy ≠ vy := fun h => hyw.symm (mul_two_eps_cancel hodd hε (by linear_combination hewy + h))
  have hex_ey : ex ≠ ey := fun h => hxy (mul_two_eps_cancel hodd hε (by linear_combination hexy + h))
  -- Check whether {ux, vy, ex} are pairwise distinct
  by_cases hL : ux ≠ vy ∧ ux ≠ ex ∧ vy ≠ ex
  · -- LHS is a 3-finset, so multiset_eq_of_valid forces {vx, uy, ey} = {ux, vy, ex}!
    let Q : Finset (ZMod N) := {ux, vy, ex}
    let P : Multiset (ZMod N) := {vx, uy, ey}
    have hP : ∀ z ∈ P, z ∈ A := by
      intro z hz; simp [P] at hz; rcases hz with rfl | rfl | rfl <;> assumption
    have hQ : Q ⊆ A := by
      intro z hz; simp [Q] at hz; rcases hz with rfl | rfl | rfl <;> assumption
    have hQcard : #Q = 3 := by simp [Q, Finset.card_insert_of_notMem, hL.1, hL.2.1, hL.2.2]
    have hQsum : ∑ z ∈ Q, z = ux + vy + ex := by
      simp [Q, Finset.sum_insert, hL.1, hL.2.1, hL.2.2]; ring
    have hmeq := multiset_eq_of_valid hv P hP Q hQ (by rw [hQcard]; simp [P])
      (by rw [hQsum]; simp [P]; linear_combination -hsum)
    have hvx_mem : vx ∈ ({ux, vy, ex} : Finset (ZMod N)) := by
      have : vx ∈ Q.val := by rw [← hmeq]; simp [P]
      exact this
    have huy_mem : uy ∈ ({ux, vy, ex} : Finset (ZMod N)) := by
      have : uy ∈ Q.val := by rw [← hmeq]; simp [P]
      exact this
    have hey_mem : ey ∈ ({ux, vy, ex} : Finset (ZMod N)) := by
      have : ey ∈ Q.val := by rw [← hmeq]; simp [P]
      exact this
    simp only [Finset.mem_insert, Finset.mem_singleton] at hvx_mem huy_mem hey_mem
    have hvx2 : vx = vy ∨ vx = ex := hvx_mem.resolve_left hux_vx.symm
    have huy2 : uy = ux ∨ uy = ex := by
      rcases huy_mem with h | h | h
      · exact Or.inl h
      · exact absurd h huy_vy
      · exact Or.inr h
    have hey2 : ey = ux ∨ ey = vy := by
      rcases hey_mem with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h hex_ey.symm
    rcases hvx2 with hvx_eq | hvx_eq
    · -- vx = vy: since P has count 1 at vy, ey ≠ vy, so ey = ux, uy = ex!
      rcases hey2 with hey_eq | hey_eq
      · right; left
        exact ⟨hey_eq.symm, by linear_combination -hsum - hvx_eq - hey_eq⟩
      · exfalso
        have hcnt : P.count vy = Q.val.count vy := by rw [hmeq]
        have h1 : 2 ≤ P.count vy := by
          simp only [P, hvx_eq, hey_eq, Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
          split_ifs <;> omega
        have h2 : Q.val.count vy ≤ 1 := Multiset.nodup_iff_count_le_one.1 Q.nodup vy
        omega
    · -- vx = ex: so uy ≠ ex => uy = ux, and vy = ey!
      rcases huy2 with huy_eq | huy_eq
      · left
        have hux_val : ux = ex + 2 * ε * (w - x) := by linear_combination -hewx + hvx_eq
        exact ⟨hux_val, by rw [huy_eq, hux_val]⟩
      · exfalso
        have hcnt : P.count ex = Q.val.count ex := by rw [hmeq]
        have h1 : 2 ≤ P.count ex := by
          simp only [P, hvx_eq, huy_eq, Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
          split_ifs <;> omega
        have h2 : Q.val.count ex ≤ 1 := Multiset.nodup_iff_count_le_one.1 Q.nodup ex
        omega
  · -- LHS has a duplicate; so RHS must ALSO have a duplicate (by no_two_plus_one_eq_three)!
    have hR : vx = uy ∨ vx = ey ∨ uy = ey := by
      by_contra hR
      push Not at hR
      have hL' : ux = vy ∨ ux = ex ∨ vy = ex := by tauto
      rcases hL' with h | h | h
      · exact no_two_plus_one_eq_three hv hux hex hvx huy hey hR.1 hR.2.1 hR.2.2
          (by linear_combination hsum + h)
      · exact no_two_plus_one_eq_three hv hux hvy hvx huy hey hR.1 hR.2.1 hR.2.2
          (by linear_combination hsum + h)
      · exact no_two_plus_one_eq_three hv hvy hux hvx huy hey hR.1 hR.2.1 hR.2.2
          (by linear_combination hsum + h)
    have hL' : ux = vy ∨ ux = ex ∨ vy = ex := by tauto
    rcases hL' with h1 | h1 | h1 <;> rcases hR with h2 | h2 | h2
    · -- ux = vy ∧ vx = uy => 2*(w-x) = 2*(y-w) => x + y = 2w (3-AP)
      exfalso
      have h3 : x + y = 2 * w := by
        have := mul_two_eps_cancel hodd hε (by linear_combination hewx + hewy + h1 - h2 :
          2 * ε * (2 * w) = 2 * ε * (x + y))
        exact this.symm
      exact hxy (by have := no_3ap_of_valid_odd hodd hv hx hy hw h3; rw [this.1, this.2])
    · -- ux = vy ∧ vx = ey (B3)
      right; right; right; right; left
      have hux_val : ux = ey + 2 * ε * (w - x) := by linear_combination -hewx + h2
      exact ⟨hux_val, by linear_combination -hewy - h1 + hux_val⟩
    · -- ux = vy ∧ uy = ey (B4)
      right; right; right; right; right; left
      exact ⟨by linear_combination h1 + hewy + h2, h2⟩
    · -- ux = ex ∧ vx = uy (B5)
      right; right; right; right; right; right; left
      exact ⟨h1, by linear_combination -h2 + hewx + h1⟩
    · -- ux = ex ∧ vx = ey => 2*(w-x) = 2*(x-y) => w + y = 2x (3-AP)
      exfalso
      have h3 : w + y = 2 * x := by
        have := mul_two_eps_cancel hodd hε (by linear_combination hewx - hexy + h1 - h2 :
          2 * ε * (w + y) = 2 * ε * (2 * x))
        exact this
      exact hyw.symm (by have := no_3ap_of_valid_odd hodd hv hw hy hx h3; rw [this.1, this.2])
    · -- ux = ex ∧ uy = ey (B1)
      right; right; left
      exact ⟨h1, h2⟩
    · -- vy = ex ∧ vx = uy (B6)
      right; right; right; right; right; right; right
      have huy_val : uy = ex + 2 * ε * (w - y) := by linear_combination -hewy + h1
      exact ⟨by linear_combination -hewx + h2 + huy_val, huy_val⟩
    · -- vy = ex ∧ vx = ey (B2)
      right; right; right; left
      exact ⟨by linear_combination -hewx + h2, by linear_combination -hewy + h1⟩
    · -- vy = ex ∧ uy = ey => 2*(w-y) = 2*(y-x) => w + x = 2y (3-AP)
      exfalso
      have h3 : w + x = 2 * y := by
        have := mul_two_eps_cancel hodd hε (by linear_combination hewy + hexy - h1 + h2 :
          2 * ε * (w + x) = 2 * ε * (2 * y))
        exact this
      exact hxw.symm (by have := no_3ap_of_valid_odd hodd hv hw hx hy h3; rw [this.1, this.2])

/-- Extending a vertex-induced `L`-clique `W` (`#W ≥ 3`) by one `L`-common neighbor `w ∈ A \ W`:
either `w` joins the vertex-induced clique or `w` is a Type-1 outlier for ALL of `W`. -/
private lemma L_clique_extend_vertex {N : ℕ} (hodd : N % 2 = 1) {A W : Finset (ZMod N)}
    (hv : IsValidMod A) (hWA : W ⊆ A) (hW3 : 3 ≤ #W)
    {ε C : ZMod N} (hε : ε = 1 ∨ ε = -1)
    (hV : ∀ x ∈ W, 2 * ε * x + C ∈ A)
    {w : ZMod N} (hwA : w ∈ A) (hwW : w ∉ W)
    (hwL : ∀ x ∈ W, ∃ u ∈ A, ∃ v ∈ A, 2 * (w - x) = u - v) :
    2 * ε * w + C ∈ A ∨ ∀ x ∈ W, 4 * ε * x + C - 2 * ε * w ∈ A := by
  classical
  -- Helper: given distinct x, y ∈ W with witnesses 2*ε*(w-x) = ux - vx, 2*ε*(w-y) = uy - vy,
  -- classify ux - C and uy - C.
  have pair_cases : ∀ {x y ux vx uy vy : ZMod N}, x ∈ W → y ∈ W → x ≠ y →
      ux ∈ A → vx ∈ A → uy ∈ A → vy ∈ A →
      2 * ε * (w - x) = ux - vx → 2 * ε * (w - y) = uy - vy →
      (ux = 2 * ε * w + C ∧ uy = 2 * ε * w + C) ∨
      (ux = 2 * ε * y + C ∧ uy = 2 * ε * x + C) ∨
      (ux = 2 * ε * x + C ∧ uy = 2 * ε * y + C) ∨
      (ux = 2 * ε * (w - x + y) + C ∧ uy = 2 * ε * (w - y + x) + C) ∨
      (ux = 2 * ε * (w - x + y) + C ∧ uy = 2 * ε * (2 * w - x) + C) ∨
      (ux = 2 * ε * (2 * y - w) + C ∧ uy = 2 * ε * y + C) ∨
      (ux = 2 * ε * x + C ∧ uy = 2 * ε * (2 * x - w) + C) ∨
      (ux = 2 * ε * (2 * w - y) + C ∧ uy = 2 * ε * (w - y + x) + C) := by
    intro x y ux vx uy vy hx hy hxy hux hvx huy hvy hewx hewy
    have hxw : x ≠ w := fun h => hwW (h ▸ hx)
    have hyw : y ≠ w := fun h => hwW (h ▸ hy)
    have htri := L_triangle_outcomes hodd hv hε (hWA hx) (hWA hy) hwA
      (hV x hx) (hV y hy) hux hvx huy hvy hxy hxw hyw (by ring) hewx hewy
    rcases htri with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact ⟨by linear_combination h1, by linear_combination h2⟩
    · right; left; exact ⟨h1, h2⟩
    · right; right; left; exact ⟨h1, h2⟩
    · right; right; right; left; exact ⟨by linear_combination h1, by linear_combination h2⟩
    · right; right; right; right; left; exact ⟨by linear_combination h1, by linear_combination h2⟩
    · right; right; right; right; right; left; exact ⟨by linear_combination h1, h2⟩
    · right; right; right; right; right; right; left; exact ⟨h1, by linear_combination h2⟩
    · right; right; right; right; right; right; right; exact ⟨by linear_combination h1, by linear_combination h2⟩
  -- Helper: if ∃ x ∈ W with ux = 2*ε*w + C, then 2*ε*w + C ∈ A directly!
  -- First pick 3 distinct elements a, b, c ∈ W
  obtain ⟨a, haW⟩ := Finset.card_pos.1 (by omega : 0 < #W)
  have hW2 : 2 ≤ #(W.erase a) := by rw [Finset.card_erase_of_mem haW]; omega
  obtain ⟨b, hbWa, c, hcWa, hbc⟩ := Finset.one_lt_card.1 (by omega : 1 < #(W.erase a))
  have hbW : b ∈ W := (Finset.mem_erase.1 hbWa).2
  have hcW : c ∈ W := (Finset.mem_erase.1 hcWa).2
  have hab : a ≠ b := (Finset.mem_erase.1 hbWa).1.symm
  have hac : a ≠ c := (Finset.mem_erase.1 hcWa).1.symm
  have haw : a ≠ w := fun h => hwW (h ▸ haW)
  have hbw : b ≠ w := fun h => hwW (h ▸ hbW)
  have hcw : c ≠ w := fun h => hwW (h ▸ hcW)
  rcases isLEdge_eps hε (hwL a haW) with ⟨ua, hua, va, hva, hewa⟩
  rcases isLEdge_eps hε (hwL b hbW) with ⟨ub, hub, vb, hvb, hewb⟩
  rcases isLEdge_eps hε (hwL c hcW) with ⟨uc, huc, vc, hvc, hewc⟩
  -- Shortcut: if any of ua, ub, uc equals 2*ε*w + C, we win immediately!
  by_cases hwin : ua = 2 * ε * w + C ∨ ub = 2 * ε * w + C ∨ uc = 2 * ε * w + C
  · left
    rcases hwin with h | h | h
    · exact h ▸ hua
    · exact h ▸ hub
    · exact h ▸ huc
  push Not at hwin
  rcases hwin with ⟨hua_ne_w, hub_ne_w, huc_ne_w⟩
  -- Helper to kill equalities of the form 2*ε*(...) = 0 among a, b, c, w
  have kill_3ap : ∀ {p q r : ZMod N}, p ∈ A → q ∈ A → r ∈ A → p ≠ q →
      p + q = 2 * r → False := fun hp hq hr hpq heq =>
    hpq (by have := no_3ap_of_valid_odd hodd hv hp hq hr heq; rw [this.1, this.2])
  have kill_sidon : ∀ {p q r s : ZMod N}, p ∈ A → q ∈ A → r ∈ A → s ∈ A →
      r ≠ s → p ≠ r → p ≠ s → p + q = r + s → False := fun hp hq hr hs hrs hpr hps heq => by
    rcases sidon_of_valid hv hp hq hr hs hrs heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hpr h1
    · exact hps h1
  -- Helper: if ua = 2*ε*a + C AND ub = 2*ε*b + C, then EVERY x ∈ W has ux = 2*ε*x + C!
  have finish_outlier : ∀ {p q up vp uq vq : ZMod N}, p ∈ W → q ∈ W → p ≠ q →
      up ∈ A → vp ∈ A → uq ∈ A → vq ∈ A →
      2 * ε * (w - p) = up - vp → 2 * ε * (w - q) = uq - vq →
      up = 2 * ε * p + C → uq = 2 * ε * q + C →
      ∀ x ∈ W, 4 * ε * x + C - 2 * ε * w ∈ A := by
    intro p q up vp uq vq hpW hqW hpq hup hvp huq hvq hewp hewq hup_eq huq_eq x hxW
    by_cases hxp : x = p
    · subst hxp
      have : 4 * ε * x + C - 2 * ε * w = vp := by linear_combination -hewp - hup_eq
      exact this ▸ hvp
    by_cases hxq : x = q
    · subst hxq
      have : 4 * ε * x + C - 2 * ε * w = vq := by linear_combination -hewq - huq_eq
      exact this ▸ hvq
    rcases isLEdge_eps hε (hwL x hxW) with ⟨ux, hux, vx, hvx, hewx⟩
    have hpx := pair_cases hpW hxW (Ne.symm hxp) hup hvp hux hvx hewp hewx
    have hqx := pair_cases hqW hxW (Ne.symm hxq) huq hvq hux hvx hewq hewx
    have hpw : p ≠ w := fun h => hwW (h ▸ hpW)
    have hqw : q ≠ w := fun h => hwW (h ▸ hqW)
    have hxw : x ≠ w := fun h => hwW (h ▸ hxW)
    -- From hpx with up = 2*ε*p + C, only B1 (ux = 2*ε*x+C) or B5 (ux = 2*ε*(2*p-w)+C) survives!
    have hux_p : ux = 2 * ε * x + C ∨ ux = 2 * ε * (2 * p - w) + C := by
      rcases hpx with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
      · exact absurd (mul_two_eps_cancel hodd hε (by linear_combination h1 - hup_eq)) hpw
      · exact absurd (mul_two_eps_cancel hodd hε (by linear_combination h1 - hup_eq)) (Ne.symm hxp)
      · exact Or.inl h2
      · exfalso; exact kill_3ap hwA (hWA hxW) (hWA hpW) hxw.symm
          (mul_two_eps_cancel hodd hε (by linear_combination hup_eq - h1))
      · exfalso; exact kill_3ap hwA (hWA hxW) (hWA hpW) hxw.symm
          (mul_two_eps_cancel hodd hε (by linear_combination hup_eq - h1))
      · exfalso; exact kill_3ap (hWA hpW) hwA (hWA hxW) hpw
          (mul_two_eps_cancel hodd hε (by linear_combination h1 - hup_eq))
      · exact Or.inr h2
      · exfalso; exact kill_3ap (hWA hpW) (hWA hxW) hwA (Ne.symm hxp)
          (mul_two_eps_cancel hodd hε (by linear_combination h1 - hup_eq))
    have hux_q : ux = 2 * ε * x + C ∨ ux = 2 * ε * (2 * q - w) + C := by
      rcases hqx with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
      · exact absurd (mul_two_eps_cancel hodd hε (by linear_combination h1 - huq_eq)) hqw
      · exact absurd (mul_two_eps_cancel hodd hε (by linear_combination h1 - huq_eq)) (Ne.symm hxq)
      · exact Or.inl h2
      · exfalso; exact kill_3ap hwA (hWA hxW) (hWA hqW) hxw.symm
          (mul_two_eps_cancel hodd hε (by linear_combination huq_eq - h1))
      · exfalso; exact kill_3ap hwA (hWA hxW) (hWA hqW) hxw.symm
          (mul_two_eps_cancel hodd hε (by linear_combination huq_eq - h1))
      · exfalso; exact kill_3ap (hWA hqW) hwA (hWA hxW) hqw
          (mul_two_eps_cancel hodd hε (by linear_combination h1 - huq_eq))
      · exact Or.inr h2
      · exfalso; exact kill_3ap (hWA hqW) (hWA hxW) hwA (Ne.symm hxq)
          (mul_two_eps_cancel hodd hε (by linear_combination h1 - huq_eq))
    rcases hux_p with h1 | h1
    · have : 4 * ε * x + C - 2 * ε * w = vx := by linear_combination -hewx - h1
      exact this ▸ hvx
    · rcases hux_q with h2 | h2
      · have : 4 * ε * x + C - 2 * ε * w = vx := by linear_combination -hewx - h2
        exact this ▸ hvx
      · exfalso
        have hpq_eq : 2 * p = 2 * q := mul_two_eps_cancel hodd hε (by linear_combination h2 - h1)
        exact hpq (mul_two_cancel hodd hpq_eq)
  -- Helper: if ONE of a, b, c (say p) has up = 2*ε*p + C, then one of the other two ALSO has u = 2*ε*q + C!
  have from_one : ∀ {p q r up vp uq vq ur vr : ZMod N},
      p ∈ W → q ∈ W → r ∈ W → p ≠ q → p ≠ r → q ≠ r →
      up ∈ A → vp ∈ A → uq ∈ A → vq ∈ A → ur ∈ A → vr ∈ A →
      2 * ε * (w - p) = up - vp → 2 * ε * (w - q) = uq - vq → 2 * ε * (w - r) = ur - vr →
      up = 2 * ε * p + C → uq ≠ 2 * ε * w + C → ur ≠ 2 * ε * w + C →
      uq = 2 * ε * q + C ∨ ur = 2 * ε * r + C := by
    intro p q r up vp uq vq ur vr hpW hqW hrW hpq hpr hqr hup hvp huq hvq hur hvr
      hewp hewq hewr hup_eq huq_nw hur_nw
    have hpw : p ≠ w := fun h => hwW (h ▸ hpW)
    have hqw : q ≠ w := fun h => hwW (h ▸ hqW)
    have hrw : r ≠ w := fun h => hwW (h ▸ hrW)
    have hpq_c := pair_cases hpW hqW hpq hup hvp huq hvq hewp hewq
    have hpr_c := pair_cases hpW hrW hpr hup hvp hur hvr hewp hewr
    have hqr_c := pair_cases hqW hrW hqr huq hvq hur hvr hewq hewr
    have huq2 : uq = 2 * ε * q + C ∨ uq = 2 * ε * (2 * p - w) + C := by
      rcases hpq_c with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
      · exact absurd (mul_two_eps_cancel hodd hε (by linear_combination h1 - hup_eq)) hpw
      · exact absurd (mul_two_eps_cancel hodd hε (by linear_combination h1 - hup_eq)) hpq
      · exact Or.inl h2
      · exfalso; exact kill_3ap hwA (hWA hqW) (hWA hpW) hqw.symm
          (mul_two_eps_cancel hodd hε (by linear_combination hup_eq - h1))
      · exfalso; exact kill_3ap hwA (hWA hqW) (hWA hpW) hqw.symm
          (mul_two_eps_cancel hodd hε (by linear_combination hup_eq - h1))
      · exfalso; exact kill_3ap (hWA hpW) hwA (hWA hqW) hpw
          (mul_two_eps_cancel hodd hε (by linear_combination h1 - hup_eq))
      · exact Or.inr h2
      · exfalso; exact kill_3ap (hWA hpW) (hWA hqW) hwA hpq
          (mul_two_eps_cancel hodd hε (by linear_combination h1 - hup_eq))
    have hur2 : ur = 2 * ε * r + C ∨ ur = 2 * ε * (2 * p - w) + C := by
      rcases hpr_c with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
      · exact absurd (mul_two_eps_cancel hodd hε (by linear_combination h1 - hup_eq)) hpw
      · exact absurd (mul_two_eps_cancel hodd hε (by linear_combination h1 - hup_eq)) hpr
      · exact Or.inl h2
      · exfalso; exact kill_3ap hwA (hWA hrW) (hWA hpW) hrw.symm
          (mul_two_eps_cancel hodd hε (by linear_combination hup_eq - h1))
      · exfalso; exact kill_3ap hwA (hWA hrW) (hWA hpW) hrw.symm
          (mul_two_eps_cancel hodd hε (by linear_combination hup_eq - h1))
      · exfalso; exact kill_3ap (hWA hpW) hwA (hWA hrW) hpw
          (mul_two_eps_cancel hodd hε (by linear_combination h1 - hup_eq))
      · exact Or.inr h2
      · exfalso; exact kill_3ap (hWA hpW) (hWA hrW) hwA hpr
          (mul_two_eps_cancel hodd hε (by linear_combination h1 - hup_eq))
    rcases huq2 with hq1 | hq1
    · exact Or.inl hq1
    rcases hur2 with hr1 | hr1
    · exact Or.inr hr1
    -- Both uq and ur equal 2*ε*(2*p - w) + C! Check all 8 outcomes of hqr_c!
    exfalso
    rcases hqr_c with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact huq_nw h1
    · exact kill_3ap (hWA hrW) hwA (hWA hpW) hrw
        (mul_two_eps_cancel hodd hε (by linear_combination hq1 - h1))
    · exact kill_3ap (hWA hqW) hwA (hWA hpW) hqw
        (mul_two_eps_cancel hodd hε (by linear_combination hq1 - h1))
    · have : 2 * q = 2 * r := mul_two_eps_cancel hodd hε (by linear_combination h1 - h2 + hr1 - hq1)
      exact hqr (mul_two_cancel hodd this)
    · have : r = w := mul_two_eps_cancel hodd hε (by linear_combination hq1 - hr1 - h1 + h2)
      exact hrw this
    · have : 2 * p = 2 * r := mul_two_eps_cancel hodd hε (by linear_combination h1 - hq1)
      exact hpr (mul_two_cancel hodd this)
    · exact kill_3ap (hWA hqW) hwA (hWA hpW) hqw
        (mul_two_eps_cancel hodd hε (by linear_combination hq1 - h1))
    · have : w = q := mul_two_eps_cancel hodd hε (by linear_combination hq1 - hr1 - h1 + h2)
      exact hqw this.symm
  -- Now split on whether ANY of ua, ub, uc equals 2*ε*x + C!
  by_cases ha_out : ua = 2 * ε * a + C
  · right
    rcases from_one haW hbW hcW hab hac hbc hua hva hub hvb huc hvc hewa hewb hewc
      ha_out hub_ne_w huc_ne_w with hb_out | hc_out
    · exact finish_outlier haW hbW hab hua hva hub hvb hewa hewb ha_out hb_out
    · exact finish_outlier haW hcW hac hua hva huc hvc hewa hewc ha_out hc_out
  by_cases hb_out : ub = 2 * ε * b + C
  · right
    rcases from_one hbW haW hcW hab.symm hbc hac hub hvb hua hva huc hvc hewb hewa hewc
      hb_out hua_ne_w huc_ne_w with ha_out' | hc_out
    · exact absurd ha_out' ha_out
    · exact finish_outlier hbW hcW hbc hub hvb huc hvc hewb hewc hb_out hc_out
  by_cases hc_out : uc = 2 * ε * c + C
  · right
    rcases from_one hcW haW hbW hac.symm hbc.symm hab huc hvc hua hva hub hvb hewc hewa hewb
      hc_out hua_ne_w hub_ne_w with ha_out' | hb_out'
    · exact absurd ha_out' ha_out
    · exact absurd hb_out' hb_out
  -- None of a, b, c has u_x = 2*ε*w + C or 2*ε*x + C: ONLY {D2, B2, B3, B6} on (a,b) and (a,c)!
  exfalso
  have hab_c := pair_cases haW hbW hab hua hva hub hvb hewa hewb
  have hac_c := pair_cases haW hcW hac hua hva huc hvc hewa hewc
  have hua_b : ua = 2 * ε * b + C ∨ ua = 2 * ε * (w - a + b) + C ∨ ua = 2 * ε * (2 * w - b) + C := by
    rcases hab_c with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · exact absurd h1 hua_ne_w
    · exact Or.inl h1
    · exact absurd h1 ha_out
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inl h1)
    · exact absurd h2 hb_out
    · exact absurd h1 ha_out
    · exact Or.inr (Or.inr h1)
  have hua_c : ua = 2 * ε * c + C ∨ ua = 2 * ε * (w - a + c) + C ∨ ua = 2 * ε * (2 * w - c) + C := by
    rcases hac_c with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · exact absurd h1 hua_ne_w
    · exact Or.inl h1
    · exact absurd h1 ha_out
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inl h1)
    · exact absurd h2 hc_out
    · exact absurd h1 ha_out
    · exact Or.inr (Or.inr h1)
  rcases hua_b with h1 | h1 | h1 <;> rcases hua_c with h2 | h2 | h2
  · exact hbc (mul_two_eps_cancel hodd hε (by linear_combination h2 - h1))
  · exact kill_sidon (hWA haW) (hWA hbW) hwA (hWA hcW) hcw.symm haw hac
      (mul_two_eps_cancel hodd hε (by linear_combination h2 - h1))
  · exact kill_3ap (hWA hbW) (hWA hcW) hwA hbc
      (mul_two_eps_cancel hodd hε (by linear_combination h2 - h1))
  · exact kill_sidon (hWA haW) (hWA hcW) hwA (hWA hbW) hbw.symm haw hab
      (mul_two_eps_cancel hodd hε (by linear_combination h1 - h2))
  · exact hbc (mul_two_eps_cancel hodd hε (by linear_combination h2 - h1))
  · exact kill_sidon (hWA hbW) (hWA hcW) hwA (hWA haW) haw.symm hbw hab.symm
      (mul_two_eps_cancel hodd hε (by linear_combination h2 - h1))
  · exact kill_3ap (hWA hbW) (hWA hcW) hwA hbc
      (mul_two_eps_cancel hodd hε (by linear_combination h1 - h2))
  · exact kill_sidon (hWA hbW) (hWA hcW) hwA (hWA haW) haw.symm hbw hab.symm
      (mul_two_eps_cancel hodd hε (by linear_combination h1 - h2))
  · exact hbc (mul_two_eps_cancel hodd hε (by linear_combination h1 - h2))

/-- Every `L`-triangle is either vertex-induced or has a Type-1 outlier. -/
private lemma L_triangle_class {N : ℕ} (hodd : N % 2 = 1) {A : Finset (ZMod N)}
    (hv : IsValidMod A) {x y w : ZMod N} (hx : x ∈ A) (hy : y ∈ A) (hw : w ∈ A)
    (hxy : x ≠ y) (hxw : x ≠ w) (hyw : y ≠ w)
    (hLxy : ∃ u ∈ A, ∃ v ∈ A, 2 * (x - y) = u - v)
    (hLwx : ∃ u ∈ A, ∃ v ∈ A, 2 * (w - x) = u - v)
    (hLwy : ∃ u ∈ A, ∃ v ∈ A, 2 * (w - y) = u - v) :
    (∃ ε : ZMod N, (ε = 1 ∨ ε = -1) ∧ ∃ C : ZMod N,
      2 * ε * x + C ∈ A ∧ 2 * ε * y + C ∈ A ∧ 2 * ε * w + C ∈ A) ∨
    (∃ p q r : ZMod N, ({p, q, r} : Finset (ZMod N)) = {x, y, w} ∧
      p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
      ∃ ε : ZMod N, (ε = 1 ∨ ε = -1) ∧ ∃ C : ZMod N,
        2 * ε * q + C ∈ A ∧ 2 * ε * r + C ∈ A ∧
        4 * ε * q + C - 2 * ε * p ∈ A ∧ 4 * ε * r + C - 2 * ε * p ∈ A) := by
  rcases hLxy with ⟨ex, hex, ey, hey, hexy⟩
  rcases hLwx with ⟨ux, hux, vx, hvx, hewx⟩
  rcases hLwy with ⟨uy, huy, vy, hvy, hewy⟩
  have htri := L_triangle_outcomes hodd hv (Or.inl rfl) hx hy hw hex hey hux hvx huy hvy
    hxy hxw hyw (by linear_combination hexy) (by linear_combination hewx) (by linear_combination hewy)
  rcases htri with ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · -- D1: vertex-induced ε = 1, C = ex - 2*x
    left; refine ⟨1, Or.inl rfl, ex - 2 * x, ?_, ?_, ?_⟩
    · exact (by ring : ex = 2 * 1 * x + (ex - 2 * x)) ▸ hex
    · exact (by linear_combination hexy : ey = 2 * 1 * y + (ex - 2 * x)) ▸ hey
    · exact (by linear_combination h1 : ux = 2 * 1 * w + (ex - 2 * x)) ▸ hux
  · -- D2: vertex-induced ε = -1, C = ey + 2*x
    left; refine ⟨-1, Or.inr rfl, ey + 2 * x, ?_, ?_, ?_⟩
    · exact (by ring : ey = 2 * (-1) * x + (ey + 2 * x)) ▸ hey
    · exact (by linear_combination -hexy : ex = 2 * (-1) * y + (ey + 2 * x)) ▸ hex
    · exact (by linear_combination hewx + h1 : vx = 2 * (-1) * w + (ey + 2 * x)) ▸ hvx
  · -- B1: outlier w, ε = 1, C = ex - 2*x
    right; refine ⟨w, x, y, by ext z; simp; tauto, hxw.symm, hyw.symm, hxy,
      1, Or.inl rfl, ex - 2 * x, ?_, ?_, ?_, ?_⟩
    · exact (by ring : ex = 2 * 1 * x + (ex - 2 * x)) ▸ hex
    · exact (by linear_combination hexy : ey = 2 * 1 * y + (ex - 2 * x)) ▸ hey
    · exact (by linear_combination hewx + h1 : vx = 4 * 1 * x + (ex - 2 * x) - 2 * 1 * w) ▸ hvx
    · exact (by linear_combination hewy + h2 + hexy : vy = 4 * 1 * y + (ex - 2 * x) - 2 * 1 * w) ▸ hvy
  · -- B2: outlier w, ε = -1, C = ey + 2*x
    right; refine ⟨w, x, y, by ext z; simp; tauto, hxw.symm, hyw.symm, hxy,
      -1, Or.inr rfl, ey + 2 * x, ?_, ?_, ?_, ?_⟩
    · exact (by ring : ey = 2 * (-1) * x + (ey + 2 * x)) ▸ hey
    · exact (by linear_combination -hexy : ex = 2 * (-1) * y + (ey + 2 * x)) ▸ hex
    · exact (by linear_combination h1 : ux = 4 * (-1) * x + (ey + 2 * x) - 2 * (-1) * w) ▸ hux
    · exact (by linear_combination h2 - hexy : uy = 4 * (-1) * y + (ey + 2 * x) - 2 * (-1) * w) ▸ huy
  · -- B3: outlier y, ε = 1, C = ey - 2*x
    right; refine ⟨y, w, x, by ext z; simp; tauto, hyw, hxy.symm, hxw.symm,
      1, Or.inl rfl, ey - 2 * x, ?_, ?_, ?_, ?_⟩
    · exact (by linear_combination h1 : ux = 2 * 1 * w + (ey - 2 * x)) ▸ hux
    · exact (by ring : ey = 2 * 1 * x + (ey - 2 * x)) ▸ hey
    · exact (by linear_combination h2 : uy = 4 * 1 * w + (ey - 2 * x) - 2 * 1 * y) ▸ huy
    · exact (by linear_combination -hexy : ex = 4 * 1 * x + (ey - 2 * x) - 2 * 1 * y) ▸ hex
  · -- B4: outlier x, ε = -1, C = ey + 2*y
    right; refine ⟨x, w, y, by ext z; simp; tauto, hxw, hxy, hyw.symm,
      -1, Or.inr rfl, ey + 2 * y, ?_, ?_, ?_, ?_⟩
    · exact (by linear_combination h1 : ux = 2 * (-1) * w + (ey + 2 * y)) ▸ hux
    · exact (by ring : ey = 2 * (-1) * y + (ey + 2 * y)) ▸ hey
    · exact (by linear_combination h1 + hewx : vx = 4 * (-1) * w + (ey + 2 * y) - 2 * (-1) * x) ▸ hvx
    · exact (by linear_combination -hexy : ex = 4 * (-1) * y + (ey + 2 * y) - 2 * (-1) * x) ▸ hex
  · -- B5: outlier y, ε = -1, C = ex + 2*x
    right; refine ⟨y, x, w, by ext z; simp; tauto, hxy.symm, hyw, hxw,
      -1, Or.inr rfl, ex + 2 * x, ?_, ?_, ?_, ?_⟩
    · exact (by ring : ex = 2 * (-1) * x + (ex + 2 * x)) ▸ hex
    · exact (by linear_combination h2 : uy = 2 * (-1) * w + (ex + 2 * x)) ▸ huy
    · exact (by linear_combination hexy : ey = 4 * (-1) * x + (ex + 2 * x) - 2 * (-1) * y) ▸ hey
    · exact (by linear_combination h2 + hewy : vy = 4 * (-1) * w + (ex + 2 * x) - 2 * (-1) * y) ▸ hvy
  · -- B6: outlier x, ε = 1, C = ex - 2*y
    right; refine ⟨x, w, y, by ext z; simp; tauto, hxw, hxy, hyw.symm,
      1, Or.inl rfl, ex - 2 * y, ?_, ?_, ?_, ?_⟩
    · exact (by linear_combination h2 : uy = 2 * 1 * w + (ex - 2 * y)) ▸ huy
    · exact (by ring : ex = 2 * 1 * y + (ex - 2 * y)) ▸ hex
    · exact (by linear_combination h1 : ux = 4 * 1 * w + (ex - 2 * y) - 2 * 1 * x) ▸ hux
    · exact (by linear_combination hexy : ey = 4 * 1 * y + (ex - 2 * y) - 2 * 1 * x) ▸ hey

/-- Helper for the symmetric `(B3, B3, B1)` and `(B6, B1, B3)` 5-torsion kill in `L-K_4`. -/
private lemma L_K4_kill_5tor {N : ℕ} (hodd : N % 2 = 1) {A : Finset (ZMod N)}
    (hv : IsValidMod A) {p q r w ε C sp sq tp tq up : ZMod N}
    (hε : ε = 1 ∨ ε = -1)
    (hpA : p ∈ A) (hqA : q ∈ A) (hr : r ∈ A) (hw : w ∈ A)
    (hsp : sp ∈ A) (hsq : sq ∈ A) (htp : tp ∈ A) (htq : tq ∈ A) (hup : up ∈ A)
    (hpq : p ≠ q) (hpr : p ≠ r) (hpw : p ≠ w) (hqr : q ≠ r) (hqw : q ≠ w) (_hrw : r ≠ w)
    (hsp_e : sp = 2 * ε * p + C) (hsq_e : sq = 2 * ε * q + C)
    (htp_e : tp = 4 * ε * p + C - 2 * ε * r) (htq_e : tq = 4 * ε * q + C - 2 * ε * r)
    (hup_e : up = 2 * ε * w - 2 * ε * p + 2 * ε * q + C)
    (hd1 : 2 * ε * (w - q) = 2 * ε * (2 * (r - p)))
    (hd2 : 2 * ε * (r + 2 * w) = 2 * ε * (p + 2 * q)) : False := by
  have h1 : w - q = 2 * (r - p) := mul_two_eps_cancel hodd hε hd1
  have h2 : r + 2 * w = p + 2 * q := mul_two_eps_cancel hodd hε hd2
  have h5 : 5 * r = 5 * p := by linear_combination h2 - 2 * h1
  rcases hε with rfl | rfl
  · have hwq_st : w - q = sp - tp := by linear_combination h1 - hsp_e + htp_e
    have hp_up : p - r = tq - up := by linear_combination h5 + 2 * h1 - htq_e + hup_e
    rcases diff_inj_of_valid hodd hv hw hqA hsp htp hqw.symm hwq_st with ⟨hw_sp, hq_tp⟩
    rcases diff_inj_of_valid hodd hv hpA hr htq hup hpr hp_up with ⟨hp_tq, _⟩
    have h4r : 4 * r = p + q + w + sq := by
      linear_combination hq_tp + hp_tq - hw_sp + htp_e + htq_e - hsp_e - hsq_e
    have hsq_p : sq ≠ p := fun h =>
      hqr (mul_two_cancel hodd (by linear_combination -h - hp_tq - htq_e + hsq_e))
    have hsq_q : sq ≠ q := fun h => by
      have h3 := no_3ap_of_valid_odd hodd hv hw hqA hpA
        (by linear_combination hw_sp + hsp_e - hsq_e + h : w + q = 2 * p)
      exact hqw (h3.2.trans h3.1.symm)
    have hsq_w : sq ≠ w := fun h =>
      hpq (mul_two_cancel hodd (by linear_combination -hw_sp - hsp_e + hsq_e - h))
    exact no_four_eq_four_distinct hv hr hpA hqA hw hsq
      hpq hpw hsq_p.symm hqw hsq_q.symm hsq_w.symm h4r
  · have hwq_st : w - q = tp - sp := by linear_combination h1 - htp_e + hsp_e
    have hp_up : p - r = up - tq := by linear_combination h5 + 2 * h1 - hup_e + htq_e
    rcases diff_inj_of_valid hodd hv hw hqA htp hsp hqw.symm hwq_st with ⟨_, hq_sp⟩
    rcases diff_inj_of_valid hodd hv hpA hr hup htq hpr hp_up with ⟨_, hr_tq⟩
    have h3ap : sq + q = 2 * p := by linear_combination hsq_e - hq_sp - hsp_e
    have h := no_3ap_of_valid_odd hodd hv hsq hqA hpA h3ap
    exact hpq h.2.symm

/-- Every `L-K_4` contains at least one vertex-induced triangle. -/
private lemma L_K4_has_vertex_triangle {N : ℕ} (hodd : N % 2 = 1) {A : Finset (ZMod N)}
    (hv : IsValidMod A) {a b r w : ZMod N}
    (ha : a ∈ A) (hb : b ∈ A) (hr : r ∈ A) (hw : w ∈ A)
    (hab : a ≠ b) (har : a ≠ r) (haw : a ≠ w) (hbr : b ≠ r) (hbw : b ≠ w) (hrw : r ≠ w)
    {ε C : ZMod N} (hε : ε = 1 ∨ ε = -1)
    (hsa : 2 * ε * a + C ∈ A) (hsb : 2 * ε * b + C ∈ A)
    (hta : 4 * ε * a + C - 2 * ε * r ∈ A) (htb : 4 * ε * b + C - 2 * ε * r ∈ A)
    (hLwa : ∃ u ∈ A, ∃ v ∈ A, 2 * (w - a) = u - v)
    (hLwb : ∃ u ∈ A, ∃ v ∈ A, 2 * (w - b) = u - v)
    (hLwr : ∃ u ∈ A, ∃ v ∈ A, 2 * (w - r) = u - v) :
    ∃ x y z : ZMod N, ({x, y, z} : Finset (ZMod N)) ⊆ {a, b, r, w} ∧
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      ∃ ε' : ZMod N, (ε' = 1 ∨ ε' = -1) ∧ ∃ C' : ZMod N,
        2 * ε' * x + C' ∈ A ∧ 2 * ε' * y + C' ∈ A ∧ 2 * ε' * z + C' ∈ A := by
  classical
  set sa := 2 * ε * a + C
  set sb := 2 * ε * b + C
  set ta := 4 * ε * a + C - 2 * ε * r
  set tb := 4 * ε * b + C - 2 * ε * r
  rcases isLEdge_eps hε hLwa with ⟨ua, hua, va, hva, hewa⟩
  rcases isLEdge_eps hε hLwb with ⟨ub, hub, vb, hvb, hewb⟩
  rcases isLEdge_eps hε hLwr with ⟨ur, hur, vr, hvr, hewr⟩
  have hO_ab := L_triangle_outcomes hodd hv hε ha hb hw hsa hsb hua hva hub hvb
    hab haw hbw (by ring) hewa hewb
  have hO_ra := L_triangle_outcomes hodd hv hε hr ha hw hsa hta hur hvr hua hva
    har.symm hrw haw (by ring) hewr hewa
  have hO_rb := L_triangle_outcomes hodd hv hε hr hb hw hsb htb hur hvr hub hvb
    hbr.symm hrw hbw (by ring) hewr hewb
  have hsub_abw : ({a, b, w} : Finset (ZMod N)) ⊆ {a, b, r, w} := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    rcases hz with rfl | rfl | rfl <;> simp
  have hsub_raw : ({r, a, w} : Finset (ZMod N)) ⊆ {a, b, r, w} := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    rcases hz with rfl | rfl | rfl <;> simp
  have hsub_rbw : ({r, b, w} : Finset (ZMod N)) ⊆ {a, b, r, w} := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    rcases hz with rfl | rfl | rfl <;> simp
  have hεneg : -ε = 1 ∨ -ε = -1 := by
    rcases hε with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (by ring)
  -- If any of {a, b, w}, {r, a, w}, {r, b, w} is vertex-induced (D1 or D2), return it immediately!
  rcases hO_ab with ⟨h1, _⟩ | ⟨h1, _⟩ | hO_ab'
  · refine ⟨a, b, w, hsub_abw, hab, haw, hbw, ε, hε, C, hsa, hsb, ?_⟩
    have : 2 * ε * w + C = ua := by linear_combination -h1
    rw [this]; exact hua
  · refine ⟨a, b, w, hsub_abw, hab, haw, hbw, -ε, hεneg, sb + 2 * ε * a, ?_, ?_, ?_⟩
    · have : 2 * (-ε) * a + (sb + 2 * ε * a) = sb := by ring
      rw [this]; exact hsb
    · have : 2 * (-ε) * b + (sb + 2 * ε * a) = sa := by ring
      rw [this]; exact hsa
    · have : 2 * (-ε) * w + (sb + 2 * ε * a) = va := by linear_combination -hewa - h1
      rw [this]; exact hva
  rcases hO_ra with ⟨h1, _⟩ | ⟨h1, _⟩ | hO_ra'
  · refine ⟨r, a, w, hsub_raw, har.symm, hrw, haw, ε, hε, sa - 2 * ε * r, ?_, ?_, ?_⟩
    · have : 2 * ε * r + (sa - 2 * ε * r) = sa := by ring
      rw [this]; exact hsa
    · have : 2 * ε * a + (sa - 2 * ε * r) = ta := by ring
      rw [this]; exact hta
    · have : 2 * ε * w + (sa - 2 * ε * r) = ur := by linear_combination -h1
      rw [this]; exact hur
  · refine ⟨r, a, w, hsub_raw, har.symm, hrw, haw, -ε, hεneg, ta + 2 * ε * r, ?_, ?_, ?_⟩
    · have : 2 * (-ε) * r + (ta + 2 * ε * r) = ta := by ring
      rw [this]; exact hta
    · have : 2 * (-ε) * a + (ta + 2 * ε * r) = sa := by ring
      rw [this]; exact hsa
    · have : 2 * (-ε) * w + (ta + 2 * ε * r) = vr := by linear_combination -hewr - h1
      rw [this]; exact hvr
  rcases hO_rb with ⟨h1, _⟩ | ⟨h1, _⟩ | hO_rb'
  · refine ⟨r, b, w, hsub_rbw, hbr.symm, hrw, hbw, ε, hε, sb - 2 * ε * r, ?_, ?_, ?_⟩
    · have : 2 * ε * r + (sb - 2 * ε * r) = sb := by ring
      rw [this]; exact hsb
    · have : 2 * ε * b + (sb - 2 * ε * r) = tb := by ring
      rw [this]; exact htb
    · have : 2 * ε * w + (sb - 2 * ε * r) = ur := by linear_combination -h1
      rw [this]; exact hur
  · refine ⟨r, b, w, hsub_rbw, hbr.symm, hrw, hbw, -ε, hεneg, tb + 2 * ε * r, ?_, ?_, ?_⟩
    · have : 2 * (-ε) * r + (tb + 2 * ε * r) = tb := by ring
      rw [this]; exact htb
    · have : 2 * (-ε) * b + (tb + 2 * ε * r) = sb := by ring
      rw [this]; exact hsb
    · have : 2 * (-ε) * w + (tb + 2 * ε * r) = vr := by linear_combination -hewr - h1
      rw [this]; exact hvr
  exfalso
  have k3ap : ∀ {p q s : ZMod N}, p ∈ A → q ∈ A → s ∈ A → p ≠ q →
      2 * ε * (p + q) = 2 * ε * (2 * s) → False := fun hp hq hs hpq heq =>
    hpq (by have := no_3ap_of_valid_odd hodd hv hp hq hs (mul_two_eps_cancel hodd hε heq); rw [this.1, this.2])
  have ksid : ∀ {p q s t : ZMod N}, p ∈ A → q ∈ A → s ∈ A → t ∈ A →
      s ≠ t → p ≠ s → p ≠ t → 2 * ε * (p + q) = 2 * ε * (s + t) → False :=
    fun hp hq hs ht hst hps hpt heq => by
      rcases sidon_of_valid hv hp hq hs ht hst (mul_two_eps_cancel hodd hε heq) with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hps h1
      · exact hpt h1
  have k3eq : ∀ {x y z t : ZMod N}, x ∈ A → y ∈ A → z ∈ A → t ∈ A →
      y ≠ z → y ≠ t → z ≠ t → 2 * ε * (3 * x) = 2 * ε * (y + z + t) → False :=
    fun hx hy hz ht hyz hyt hzt heq =>
      no_two_plus_one_eq_three hv hx hx hy hz ht hyz hyt hzt
        (by have := mul_two_eps_cancel hodd hε heq; linear_combination this)
  have keq : ∀ {x y : ZMod N}, x ≠ y → 2 * ε * x = 2 * ε * y → False :=
    fun hxy h => hxy (mul_two_eps_cancel hodd hε h)
  have keq2 : ∀ {x y : ZMod N}, x ≠ y → 4 * ε * x = 4 * ε * y → False :=
    fun hxy h => hxy (mul_two_eps_cancel hodd hε (mul_two_cancel hodd (by linear_combination h)))
  rcases hO_ab' with ⟨hab1, hab2⟩ | ⟨hab1, hab2⟩ | ⟨hab1, hab2⟩ | ⟨hab1, hab2⟩ | ⟨hab1, hab2⟩ | ⟨hab1, hab2⟩
  · -- ab = B1
    have hdiff : ta - va = tb - vb := by linear_combination -hewa + hewb - hab1 + hab2
    have htv_ne : ta ≠ va := fun h => hrw (mul_two_eps_cancel hodd hε (by linear_combination -hewa - hab1 - h))
    have hdi := diff_inj_of_valid hodd hv hta hva htb hvb htv_ne hdiff
    exact hab (mul_two_cancel hodd (mul_two_eps_cancel hodd hε (by linear_combination hdi.1)))
  · -- ab = B2
    rcases hO_ra' with ⟨_, hra2⟩ | ⟨_, hra2⟩ | ⟨hra1, hra2⟩ | ⟨_, hra2⟩ | ⟨hra1, hra2⟩ | ⟨_, hra2⟩
    · exact k3eq ha hb hr hw hbr hbw hrw (by linear_combination - (hra2 - hab1))
    · exact keq hab.symm (by linear_combination (hra2 - hab1))
    · rcases hO_rb' with ⟨hrb1, hrb2⟩ | ⟨hrb1, hrb2⟩ | ⟨hrb1, hrb2⟩ | ⟨hrb1, hrb2⟩ | ⟨hrb1, hrb2⟩ | ⟨hrb1, hrb2⟩
      · exact k3eq hb ha hr hw har haw hrw (by linear_combination - (hrb2 - hab2))
      · exact keq hab (by linear_combination (hrb2 - hab2))
      · exact keq2 hab (by linear_combination (hrb1 - hra1))
      · exact k3eq hb ha hr hw har haw hrw (by linear_combination - (hrb2 - hab2))
      · exact ksid hr hw ha hb hab har.symm hbr.symm (by linear_combination (hra2 - hab1) + (hrb2 - hab2))
      · exact keq hab (by linear_combination (hrb2 - hab2))
    · exact k3eq ha hb hr hw hbr hbw hrw (by linear_combination - (hra2 - hab1))
    · rcases hO_rb' with ⟨hrb1, hrb2⟩ | ⟨hrb1, hrb2⟩ | ⟨hrb1, hrb2⟩ | ⟨hrb1, hrb2⟩ | ⟨hrb1, hrb2⟩ | ⟨hrb1, hrb2⟩
      · exact k3eq hb ha hr hw har haw hrw (by linear_combination - (hrb2 - hab2))
      · exact keq hab (by linear_combination (hrb2 - hab2))
      · exact ksid hr hw ha hb hab har.symm hbr.symm (by linear_combination (hra2 - hab1) + (hrb2 - hab2))
      · exact k3eq hb ha hr hw har haw hrw (by linear_combination - (hrb2 - hab2))
      · exact keq hab (by linear_combination (hrb1 - hra1))
      · exact keq hab (by linear_combination (hrb2 - hab2))
    · exact keq hab.symm (by linear_combination (hra2 - hab1))
  · -- ab = B3
    rcases hO_ra' with ⟨_, hra2⟩ | ⟨_, hra2⟩ | ⟨hra1, hra2⟩ | ⟨_, hra2⟩ | ⟨hra1, hra2⟩ | ⟨_, hra2⟩
    · exact k3eq ha hb hr hw hbr hbw hrw (by linear_combination - (hra2 - hab1))
    · exact keq hab.symm (by linear_combination (hra2 - hab1))
    · rcases hO_rb' with ⟨hrb1, hrb2⟩ | ⟨hrb1, hrb2⟩ | ⟨hrb1, hrb2⟩ | ⟨hrb1, hrb2⟩ | ⟨hrb1, hrb2⟩ | ⟨hrb1, hrb2⟩
      · exact L_K4_kill_5tor hodd hv hε ha hb hr hw hsa hsb hta htb hua
          hab har haw hbr hbw hrw rfl rfl rfl rfl (by linear_combination hab1)
          (by linear_combination hab1 - hra2) (by linear_combination hrb2 - hab2)
      · exact keq haw.symm (by linear_combination (hrb2 - hab2))
      · exact k3ap ha hb hr hab (by linear_combination - (hrb2 - hab2))
      · exact k3ap hr hw hb hrw (by linear_combination (hra2 - hab1) + (hrb1 - hra1))
      · exact k3eq hw ha hb hr hab har hbr (by linear_combination (hrb2 - hab2))
      · exact keq haw.symm (by linear_combination (hrb2 - hab2))
    · exact k3eq ha hb hr hw hbr hbw hrw (by linear_combination - (hra2 - hab1))
    · rcases hO_rb' with ⟨hrb1, hrb2⟩ | ⟨hrb1, hrb2⟩ | ⟨hrb1, hrb2⟩ | ⟨hrb1, hrb2⟩ | ⟨hrb1, hrb2⟩ | ⟨hrb1, hrb2⟩
      · exact keq hab (by linear_combination (hrb1 - hra1))
      · exact keq haw.symm (by linear_combination (hrb2 - hab2))
      · exact k3ap ha hb hr hab (by linear_combination - (hrb2 - hab2))
      · exact k3eq hb ha hr hw har haw hrw (by linear_combination - (hrb1 - hra1))
      · exact k3eq hw ha hb hr hab har hbr (by linear_combination (hrb2 - hab2))
      · exact keq haw.symm (by linear_combination (hrb2 - hab2))
    · exact keq hab.symm (by linear_combination (hra2 - hab1))
  · -- ab = B4
    rcases hO_rb' with ⟨_, hrb2⟩ | ⟨_, hrb2⟩ | ⟨_, hrb2⟩ | ⟨_, hrb2⟩ | ⟨_, hrb2⟩ | ⟨_, hrb2⟩
    · exact keq hbr.symm (by linear_combination (hrb2 - hab2))
    · exact keq hbw (by linear_combination (hrb2 - hab2))
    · exact keq2 hrw (by linear_combination (hrb2 - hab2))
    · exact keq hbr.symm (by linear_combination (hrb2 - hab2))
    · exact keq hrw.symm (by linear_combination (hrb2 - hab2))
    · exact keq hbw (by linear_combination (hrb2 - hab2))
  · -- ab = B5
    rcases hO_ra' with ⟨_, hra2⟩ | ⟨_, hra2⟩ | ⟨_, hra2⟩ | ⟨_, hra2⟩ | ⟨_, hra2⟩ | ⟨_, hra2⟩
    · exact keq har.symm (by linear_combination (hra2 - hab1))
    · exact keq haw (by linear_combination (hra2 - hab1))
    · exact keq2 hrw (by linear_combination (hra2 - hab1))
    · exact keq har.symm (by linear_combination (hra2 - hab1))
    · exact keq hrw.symm (by linear_combination (hra2 - hab1))
    · exact keq haw (by linear_combination (hra2 - hab1))
  · -- ab = B6
    rcases hO_rb' with ⟨_, hrb2⟩ | ⟨_, hrb2⟩ | ⟨hrb1, hrb2⟩ | ⟨_, hrb2⟩ | ⟨hrb1, hrb2⟩ | ⟨_, hrb2⟩
    · exact k3eq hb ha hr hw har haw hrw (by linear_combination - (hrb2 - hab2))
    · exact keq hab (by linear_combination (hrb2 - hab2))
    · rcases hO_ra' with ⟨hra1, hra2⟩ | ⟨hra1, hra2⟩ | ⟨hra1, hra2⟩ | ⟨hra1, hra2⟩ | ⟨hra1, hra2⟩ | ⟨hra1, hra2⟩
      · exact L_K4_kill_5tor hodd hv hε hb ha hr hw hsb hsa htb hta hub
          hab.symm hbr hbw har haw hrw rfl rfl rfl rfl (by linear_combination hab2)
          (by linear_combination hab2 - hrb2) (by linear_combination hra2 - hab1)
      · exact keq hbw.symm (by linear_combination (hra2 - hab1))
      · exact k3ap ha hb hr hab (by linear_combination - (hra2 - hab1))
      · exact k3ap hr hw ha hrw (by linear_combination (hrb2 - hab2) - (hrb1 - hra1))
      · exact k3eq hw ha hb hr hab har hbr (by linear_combination (hra2 - hab1))
      · exact keq hbw.symm (by linear_combination (hra2 - hab1))
    · exact k3eq hb ha hr hw har haw hrw (by linear_combination - (hrb2 - hab2))
    · rcases hO_ra' with ⟨hra1, hra2⟩ | ⟨hra1, hra2⟩ | ⟨hra1, hra2⟩ | ⟨hra1, hra2⟩ | ⟨hra1, hra2⟩ | ⟨hra1, hra2⟩
      · exact keq hab (by linear_combination (hrb1 - hra1))
      · exact keq hbw.symm (by linear_combination (hra2 - hab1))
      · exact k3ap ha hb hr hab (by linear_combination - (hra2 - hab1))
      · exact k3eq ha hb hr hw hbr hbw hrw (by linear_combination (hrb1 - hra1))
      · exact k3eq hw ha hb hr hab har hbr (by linear_combination (hra2 - hab1))
      · exact keq hbw.symm (by linear_combination (hra2 - hab1))
    · exact keq hab (by linear_combination (hrb2 - hab2))

/-- Full `L`-clique classification for every `L`-clique `W ⊆ A` of size `≥ 3`. -/
private lemma L_clique_class {N : ℕ} (hodd : N % 2 = 1) {A : Finset (ZMod N)}
    (hv : IsValidMod A) :
    ∀ W : Finset (ZMod N), W ⊆ A → 3 ≤ #W →
      (∀ x ∈ W, ∀ y ∈ W, x ≠ y → ∃ u ∈ A, ∃ v ∈ A, 2 * (x - y) = u - v) →
      (∃ ε : ZMod N, (ε = 1 ∨ ε = -1) ∧ ∃ C : ZMod N, ∀ x ∈ W, 2 * ε * x + C ∈ A) ∨
      (∃ p ∈ W, ∃ ε : ZMod N, (ε = 1 ∨ ε = -1) ∧ ∃ C : ZMod N,
        (∀ x ∈ W.erase p, 2 * ε * x + C ∈ A) ∧
        (∀ x ∈ W.erase p, 4 * ε * x + C - 2 * ε * p ∈ A)) := by
  classical
  intro W
  induction hcard : #W using Nat.strong_induction_on generalizing W with
  | _ k ih =>
    intro hWA hk3 hWL
    by_cases hk3eq : k = 3
    · -- Base case #W = 3
      obtain ⟨x, hxW⟩ := Finset.card_pos.1 (by omega : 0 < #W)
      have hc2 : #(W.erase x) = 2 := by rw [Finset.card_erase_of_mem hxW, hcard, hk3eq]
      obtain ⟨y, hyW1⟩ := Finset.card_pos.1 (by omega : 0 < #(W.erase x))
      obtain ⟨w, hwy, hW1eq⟩ := pair_eq_of_mem_of_card_two hc2 hyW1
      have hWeq : W = {x, y, w} := by
        rw [← Finset.insert_erase hxW, hW1eq]
      have hyW : y ∈ W := (Finset.mem_erase.1 hyW1).2
      have hwW : w ∈ W := (Finset.mem_erase.1 (by rw [hW1eq]; simp)).2
      have hxy : x ≠ y := (Finset.mem_erase.1 hyW1).1.symm
      have hxw : x ≠ w := (Finset.mem_erase.1 (by rw [hW1eq]; simp)).1.symm
      have hyw : y ≠ w := hwy.symm
      rcases L_triangle_class hodd hv (hWA hxW) (hWA hyW) (hWA hwW) hxy hxw hyw
        (hWL x hxW y hyW hxy) (hWL w hwW x hxW hxw.symm) (hWL w hwW y hyW hyw.symm) with
        ⟨ε, hε, C, h1, h2, h3⟩ | ⟨p, q, r, hset, hpq, hpr, hqr, ε, hε, C, hq, hr, htq, htr⟩
      · left; refine ⟨ε, hε, C, fun z hz => ?_⟩
        rw [hWeq] at hz; simp at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      · right
        have hWset : W = {p, q, r} := by rw [hWeq, hset]
        refine ⟨p, by rw [hWset]; simp, ε, hε, C, ?_, ?_⟩
        · intro z hz; rw [hWset] at hz
          have hz1 := Finset.mem_erase.1 hz
          simp at hz1
          rcases hz1.2 with rfl | rfl | rfl
          · exact absurd rfl hz1.1
          · exact hq
          · exact hr
        · intro z hz; rw [hWset] at hz
          have hz1 := Finset.mem_erase.1 hz
          simp at hz1
          rcases hz1.2 with rfl | rfl | rfl
          · exact absurd rfl hz1.1
          · exact htq
          · exact htr
    · -- Inductive step k ≥ 4: remove one element w ∈ W
      obtain ⟨w, hwW⟩ := Finset.card_pos.1 (by omega : 0 < #W)
      let W1 := W.erase w
      have hW1card : #W1 = k - 1 := by rw [Finset.card_erase_of_mem hwW, hcard]
      have hW1A : W1 ⊆ A := (Finset.erase_subset w W).trans hWA
      have hW1L : ∀ x ∈ W1, ∀ y ∈ W1, x ≠ y → ∃ u ∈ A, ∃ v ∈ A, 2 * (x - y) = u - v :=
        fun x hx y hy hxy => hWL x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy
      rcases ih (k - 1) (by omega) W1 hW1card hW1A (by omega) hW1L with
        ⟨ε, hε, C, hV⟩ | ⟨p, hpW1, ε, hε, C, hV, hT⟩
      · -- W1 is vertex-induced: extend by w!
        rcases L_clique_extend_vertex hodd hv hW1A (by omega) hε hV (hWA hwW)
          (Finset.notMem_erase w W) (fun x hx => hWL w hwW x (Finset.mem_of_mem_erase hx)
            (Finset.mem_erase.1 hx).1.symm) with hwV | hwT
        · left; refine ⟨ε, hε, C, fun x hx => ?_⟩
          by_cases hxw : x = w
          · exact hxw ▸ hwV
          · exact hV x (Finset.mem_erase.2 ⟨hxw, hx⟩)
        · right; refine ⟨w, hwW, ε, hε, C, hV, hwT⟩
      · -- W1 has outlier p!
        have hpW : p ∈ W := Finset.mem_of_mem_erase hpW1
        have hpw : p ≠ w := (Finset.mem_erase.1 hpW1).1
        let W2 := W1.erase p
        have hW2card : #W2 = k - 2 := by rw [Finset.card_erase_of_mem hpW1, hW1card]; omega
        by_cases hk4 : k = 4
        · -- #W2 = 2: write W2 = {a, b}, W = {a, b, p, w}, apply L_K4_has_vertex_triangle!
          obtain ⟨a, ha2⟩ := Finset.card_pos.1 (by omega : 0 < #W2)
          obtain ⟨b, hba, hW2eq⟩ := pair_eq_of_mem_of_card_two (by omega : #W2 = 2) ha2
          have hb2 : b ∈ W2 := by rw [hW2eq]; simp
          have haW1 : a ∈ W1 := Finset.mem_of_mem_erase ha2
          have hbW1 : b ∈ W1 := Finset.mem_of_mem_erase hb2
          have haW : a ∈ W := Finset.mem_of_mem_erase haW1
          have hbW : b ∈ W := Finset.mem_of_mem_erase hbW1
          have hap : a ≠ p := (Finset.mem_erase.1 ha2).1
          have hbp : b ≠ p := (Finset.mem_erase.1 hb2).1
          have haw : a ≠ w := (Finset.mem_erase.1 haW1).1
          have hbw : b ≠ w := (Finset.mem_erase.1 hbW1).1
          have hWeq : W = {a, b, p, w} := by
            have : W = insert w (insert p W2) := by
              rw [Finset.insert_erase hpW1, Finset.insert_erase hwW]
            rw [this, hW2eq]; ext z; simp; tauto
          obtain ⟨x, y, z, hsub, hxy, hxz, hyz, ε', hε', C', hx', hy', hz'⟩ :=
            L_K4_has_vertex_triangle hodd hv (hWA haW) (hWA hbW) (hWA hpW) (hWA hwW)
              hba.symm hap haw hbp hbw hpw hε (hV a ha2) (hV b hb2) (hT a ha2) (hT b hb2)
              (hWL w hwW a haW haw.symm) (hWL w hwW b hbW hbw.symm) (hWL w hwW p hpW hpw.symm)
          let T3 : Finset (ZMod N) := {x, y, z}
          have hT3sub : T3 ⊆ W := by rw [hWeq]; exact hsub
          have hT3card : #T3 = 3 := by simp [T3, Finset.card_insert_of_notMem, hxy, hxz, hyz]
          have hRemcard : #(W \ T3) = 1 := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.2 hT3sub, hcard, hk4, hT3card]
          obtain ⟨q, hqRem⟩ := Finset.card_pos.1 (by omega : 0 < #(W \ T3))
          have hqW : q ∈ W := (Finset.mem_sdiff.1 hqRem).1
          have hqT3 : q ∉ T3 := (Finset.mem_sdiff.1 hqRem).2
          have hW_ins : W = insert q T3 := by
            symm; apply Finset.eq_of_subset_of_card_le
            · exact Finset.insert_subset hqW hT3sub
            · rw [Finset.card_insert_of_notMem hqT3, hT3card, hcard, hk4]
          have hT3V : ∀ u ∈ T3, 2 * ε' * u + C' ∈ A := by
            intro u hu; simp [T3] at hu; rcases hu with rfl | rfl | rfl <;> assumption
          rcases L_clique_extend_vertex hodd hv (hT3sub.trans hWA) (by omega) hε' hT3V (hWA hqW)
            hqT3 (fun u hu => hWL q hqW u (hT3sub hu) (fun h => hqT3 (h ▸ hu))) with hqV | hqT
          · left; refine ⟨ε', hε', C', fun u hu => ?_⟩
            rw [hW_ins] at hu; rcases Finset.mem_insert.1 hu with rfl | hu
            · exact hqV
            · exact hT3V u hu
          · right; refine ⟨q, hqW, ε', hε', C', ?_, ?_⟩
            · intro u hu; have : u ∈ T3 := by
                have := Finset.mem_erase.1 hu; rw [hW_ins] at this
                exact (Finset.mem_insert.1 this.2).resolve_left this.1
              exact hT3V u this
            · intro u hu; have : u ∈ T3 := by
                have := Finset.mem_erase.1 hu; rw [hW_ins] at this
                exact (Finset.mem_insert.1 this.2).resolve_left this.1
              exact hqT u this
        · -- #W2 ≥ 3: extend W2 by w!
          have hW2A : W2 ⊆ A := (Finset.erase_subset p W1).trans hW1A
          rcases L_clique_extend_vertex hodd hv hW2A (by omega) hε hV (hWA hwW)
            (fun h => Finset.notMem_erase w W (Finset.mem_of_mem_erase h))
            (fun x hx => hWL w hwW x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
              (Finset.mem_erase.1 (Finset.mem_of_mem_erase hx)).1.symm) with hwV | hwT
          · -- w joins W2! Now extend W2 ∪ {w} (= W.erase p) by p!
            let Wp := W.erase p
            have hWp_eq : Wp = insert w W2 := by
              ext x; simp only [Wp, W2, W1, Finset.mem_erase, Finset.mem_insert]
              by_cases hxw : x = w
              · subst hxw; simp [hpw.symm, hwW]
              · simp [hxw]
            have hWpV : ∀ x ∈ Wp, 2 * ε * x + C ∈ A := by
              intro x hx; rw [hWp_eq] at hx
              rcases Finset.mem_insert.1 hx with rfl | hx
              · exact hwV
              · exact hV x hx
            have hWpcard : 3 ≤ #Wp := by rw [Finset.card_erase_of_mem hpW, hcard]; omega
            rcases L_clique_extend_vertex hodd hv ((Finset.erase_subset p W).trans hWA) hWpcard
              hε hWpV (hWA hpW) (Finset.notMem_erase p W)
              (fun x hx => hWL p hpW x (Finset.mem_of_mem_erase hx)
                (Finset.mem_erase.1 hx).1.symm) with hpV | hpT
            · left; refine ⟨ε, hε, C, fun x hx => ?_⟩
              by_cases hxp : x = p
              · exact hxp ▸ hpV
              · exact hWpV x (Finset.mem_erase.2 ⟨hxp, hx⟩)
            · right; exact ⟨p, hpW, ε, hε, C, hWpV, hpT⟩
          · -- Both p and w are Type-1 outliers of W2 (#W2 ≥ 3): 1-line diff_inj_of_valid kill!
            exfalso
            obtain ⟨x, hx2, y, hy2, hxy⟩ := Finset.one_lt_card.1 (by omega : 1 < #W2)
            have h1 : (4 * ε * x + C - 2 * ε * p) - (4 * ε * x + C - 2 * ε * w) =
                (4 * ε * y + C - 2 * ε * p) - (4 * ε * y + C - 2 * ε * w) := by ring
            have hne : 4 * ε * x + C - 2 * ε * p ≠ 4 * ε * x + C - 2 * ε * w := fun h =>
              hpw (mul_two_eps_cancel hodd hε (by linear_combination -h))
            have hdi := diff_inj_of_valid hodd hv (hT x hx2) (hwT x hx2) (hT y hy2) (hwT y hy2) hne h1
            exact hxy (mul_two_cancel hodd (mul_two_eps_cancel hodd hε (by linear_combination hdi.1)))

/-- Disjointness of `S = σ(W_V)` and `T = t_p(W_T)` for any Type-1 outlier `p ∉ W_V`. -/
private lemma outlier_disjoint_S_T {N : ℕ} (hodd : N % 2 = 1) {A W_V W_T : Finset (ZMod N)}
    (hv : IsValidMod A) (hVA : W_V ⊆ A) (hTA : W_T ⊆ A)
    {p ε C : ZMod N} (hpA : p ∈ A) (hpV : p ∉ W_V) (hε : ε = 1 ∨ ε = -1) :
    Disjoint (W_V.image fun x => 2 * ε * x + C) (W_T.image fun y => 4 * ε * y + C - 2 * ε * p) := by
  rw [Finset.disjoint_left]
  intro g hg1 hg2
  rcases Finset.mem_image.1 hg1 with ⟨x, hxV, rfl⟩
  rcases Finset.mem_image.1 hg2 with ⟨y, hyT, heq⟩
  have h3ap : x + p = 2 * y := mul_two_eps_cancel hodd hε (by linear_combination -heq)
  have hxp : x ≠ p := fun h => hpV (h ▸ hxV)
  have h := no_3ap_of_valid_odd hodd hv (hVA hxV) hpA (hTA hyT) h3ap
  exact hxp (by rw [h.1, h.2])

/-- In cyclic `ZMod N`, the solution set `{x ∈ A | 3 * x = C}` has cardinality at most 3. -/
private lemma cyclic_three_torsion_le_three {N : ℕ} (hodd : N % 2 = 1)
    (A : Finset (ZMod N)) (C : ZMod N) :
    #(A.filter fun x => 3 * x = C) ≤ 3 := by
  classical
  have : NeZero N := ⟨by omega⟩
  let S := A.filter fun x => 3 * x = C
  by_cases hne : S.Nonempty
  · obtain ⟨x0, hx0⟩ := hne
    have hx0_eq : 3 * x0 = C := (Finset.mem_filter.1 hx0).2
    let f : ZMod N → ℕ := fun x => (3 * (x - x0).val) / N
    have hf_inj : Set.InjOn f (S : Set (ZMod N)) := by
      intro x hx y hy hxy
      have hx3 : 3 * (x - x0) = 0 := by
        have := (Finset.mem_filter.1 hx).2; linear_combination this - hx0_eq
      have hy3 : 3 * (y - x0) = 0 := by
        have := (Finset.mem_filter.1 hy).2; linear_combination this - hx0_eq
      have hdx : N ∣ 3 * (x - x0).val := by
        have hcast : ((3 * (x - x0).val : ℕ) : ZMod N) = 0 := by
          push_cast; rw [ZMod.natCast_zmod_val]; exact hx3
        exact (ZMod.natCast_eq_zero_iff _ _).1 hcast
      have hdy : N ∣ 3 * (y - x0).val := by
        have hcast : ((3 * (y - x0).val : ℕ) : ZMod N) = 0 := by
          push_cast; rw [ZMod.natCast_zmod_val]; exact hy3
        exact (ZMod.natCast_eq_zero_iff _ _).1 hcast
      have hmx : 3 * (x - x0).val = f x * N := (Nat.div_mul_cancel hdx).symm
      have hmy : 3 * (y - x0).val = f y * N := (Nat.div_mul_cancel hdy).symm
      have hval : (x - x0).val = (y - x0).val := by
        have : 3 * (x - x0).val = 3 * (y - x0).val := by rw [hmx, hmy, hxy]
        omega
      have hsub : x - x0 = y - x0 := ZMod.val_injective N hval
      linear_combination hsub
    have hf_sub : S.image f ⊆ Finset.range 3 := by
      intro k hk
      rcases Finset.mem_image.1 hk with ⟨x, _, rfl⟩
      rw [Finset.mem_range]
      have hlt : (x - x0).val < N := ZMod.val_lt _
      exact Nat.div_lt_of_lt_mul (by omega)
    calc #S = #(S.image f) := (Finset.card_image_of_injOn hf_inj).symm
      _ ≤ #(Finset.range 3) := Finset.card_le_card hf_sub
      _ = 3 := Finset.card_range 3
  · change #S ≤ 3; rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp

/-- If `W ⊆ A` is vertex-induced with `ε = -1`, every `x ∈ W` whose image `C - 2*x` lies in `W`
satisfies `3 * x = C`. -/
private lemma vertex_induced_neg_fixed {N : ℕ} (hodd : N % 2 = 1) {A W : Finset (ZMod N)}
    (hv : IsValidMod A) (hWA : W ⊆ A) {C : ZMod N}
    (hV : ∀ x ∈ W, 2 * (-1 : ZMod N) * x + C ∈ A)
    {x : ZMod N} (hxW : x ∈ W) (hsxW : 2 * (-1 : ZMod N) * x + C ∈ W) :
    3 * x = C := by
  let y := 2 * (-1 : ZMod N) * x + C
  let z := 2 * (-1 : ZMod N) * y + C
  have hzA : z ∈ A := hV y hsxW
  have h3ap : y + z = 2 * x := by
    dsimp only [z, y]; ring
  have h := no_3ap_of_valid_odd hodd hv (hWA hsxW) hzA (hWA hxW) h3ap
  have hyx : 2 * (-1 : ZMod N) * x + C = x := h.1
  linear_combination -hyx

/-- Translation invariance of `IsValidMod`. -/
private lemma isValidMod_translate {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A)
    (c : ZMod N) : IsValidMod (A.image (fun x => x + c)) := by
  classical
  have hinj : Function.Injective (fun x : ZMod N => x + c) := fun a b h => by linear_combination h
  intro m hm_card hm_sum b hb
  rcases Finset.mem_image.1 hb with ⟨a0, ha0, rfl⟩
  rw [Finset.card_image_of_injective A hinj, Finset.sum_image (fun _ _ _ _ h => hinj h)] at hm_card
  rw [Finset.sum_image (fun _ _ _ _ h => hinj h), Finset.sum_image (fun _ _ _ _ h => hinj h)] at hm_sum
  have hsumA : ∑ a ∈ A, (m (a + c) : ZMod N) * a = ∑ a ∈ A, a := by
    have h1 : ∑ a ∈ A, (m (a + c) : ZMod N) * (a + c) =
        (∑ a ∈ A, (m (a + c) : ZMod N) * a) + ((∑ a ∈ A, m (a + c) : ℕ) : ZMod N) * c := by
      rw [Nat.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => by ring
    have h2 : ∑ a ∈ A, (a + c) = (∑ a ∈ A, a) + (#A : ZMod N) * c := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [h1, h2, hm_card] at hm_sum
    linear_combination hm_sum
  exact hv (fun a => m (a + c)) hm_card hsumA a0 ha0

/-- Splitting `y → z + z` on a `2`-closed set `B` (`∀ x ∈ B, 2 * x ∈ B`): starting from any
nonempty multiset `P0` supported on `B`, we can increase its cardinality by any `t ≥ 1` while
preserving its sum and support in `B`, and ensuring the resulting multiset is NOT nodup. -/
private lemma multiset_split_of_two_closed {N : ℕ} (hodd : N % 2 = 1) {B : Finset (ZMod N)}
    (hclosed : ∀ x ∈ B, 2 * x ∈ B) :
    ∀ t : ℕ, 1 ≤ t → ∀ P0 : Multiset (ZMod N), (∀ x ∈ P0, x ∈ B) → P0 ≠ 0 →
      ∃ P : Multiset (ZMod N), (∀ x ∈ P, x ∈ B) ∧ P.card = P0.card + t ∧
        P.sum = P0.sum ∧ ¬ P.Nodup := by
  classical
  -- First, 2*· is surjective onto B (bijection on finite B)
  have hsurj : ∀ y ∈ B, ∃ z ∈ B, 2 * z = y := by
    have himg : B.image (fun x => 2 * x) = B := by
      apply Finset.eq_of_subset_of_card_le
      · intro y hy; rcases Finset.mem_image.1 hy with ⟨x, hx, rfl⟩; exact hclosed x hx
      · rw [Finset.card_image_of_injective B (mul_two_inj hodd)]
    intro y hy
    rw [← himg] at hy
    exact Finset.mem_image.1 hy
  -- Induction on t ≥ 1
  intro t ht
  induction t with
  | zero => omega
  | succ k ih =>
    intro P0 hP0 hne
    by_cases hk0 : k = 0
    · subst hk0
      obtain ⟨y, hyP0⟩ := Multiset.exists_mem_of_ne_zero hne
      obtain ⟨z, hzB, h2z⟩ := hsurj y (hP0 y hyP0)
      let P := z ::ₘ z ::ₘ (P0.erase y)
      refine ⟨P, ?_, ?_, ?_, ?_⟩
      · intro x hx
        simp [P] at hx
        rcases hx with rfl | hx
        · exact hzB
        · exact hP0 x (Multiset.mem_of_mem_erase hx)
      · have h1 : (P0.erase y).card + 1 = P0.card := by
          rw [Multiset.card_erase_of_mem hyP0, Nat.pred_eq_sub_one]
          have : 0 < P0.card := Multiset.card_pos.2 hne
          omega
        simp [P]; omega
      · have h1 : y + (P0.erase y).sum = P0.sum := by
          rw [← Multiset.sum_cons, Multiset.cons_erase hyP0]
        simp [P]; linear_combination h1 + h2z
      · intro hnd
        have hcnt := Multiset.nodup_iff_count_le_one.1 hnd z
        have h2 : 2 ≤ P.count z := by simp [P]
        omega
    · obtain ⟨P1, hP1B, hP1c, hP1s, _⟩ := ih (by omega) P0 hP0 hne
      have hP1ne : P1 ≠ 0 := by
        intro h; rw [h] at hP1c; simp at hP1c; omega
      obtain ⟨y, hyP1⟩ := Multiset.exists_mem_of_ne_zero hP1ne
      obtain ⟨z, hzB, h2z⟩ := hsurj y (hP1B y hyP1)
      let P := z ::ₘ z ::ₘ (P1.erase y)
      refine ⟨P, ?_, ?_, ?_, ?_⟩
      · intro x hx
        simp [P] at hx
        rcases hx with rfl | hx
        · exact hzB
        · exact hP1B x (Multiset.mem_of_mem_erase hx)
      · have h1 : (P1.erase y).card + 1 = P1.card := by
          rw [Multiset.card_erase_of_mem hyP1, Nat.pred_eq_sub_one]
          have : 0 < P1.card := Multiset.card_pos.2 hP1ne
          omega
        simp [P]; omega
      · have h1 : y + (P1.erase y).sum = P1.sum := by
          rw [← Multiset.sum_cons, Multiset.cons_erase hyP1]
        simp [P]; linear_combination h1 + h2z + hP1s
      · intro hnd
        have hcnt := Multiset.nodup_iff_count_le_one.1 hnd z
        have h2 : 2 ≤ P.count z := by simp [P]
        omega

/-- `U = 0` theorem (cyclic `ZMod N`, `#A ≥ 4`): directly proves `2 ^ #A ≤ N + 1`! -/
private lemma bound_U_eq_zero {N : ℕ} (hodd : N % 2 = 1) {A : Finset (ZMod N)}
    (hv : IsValidMod A) (hn4 : 4 ≤ #A)
    (hU0 : #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) = 0) :
    2 ^ #A ≤ N + 1 := by
  classical
  have : NeZero N := ⟨by omega⟩
  have hAL : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∃ u ∈ A, ∃ v ∈ A, 2 * (x - y) = u - v := by
    intro x hx y hy hxy
    by_contra hno
    have hmem : (x, y) ∈ A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v :=
      Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hx, hy, hxy⟩, hno⟩
    have : 0 < #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) :=
      Finset.card_pos.2 ⟨(x, y), hmem⟩
    omega
  -- Classify the full L-clique A (#A ≥ 4): no outlier (since 2*(#A-1) > #A), and ε ≠ -1 (3-torsion ≤ 3 < #A)!
  rcases L_clique_class hodd hv A (Finset.Subset.refl A) (by omega) hAL with
    ⟨ε, hε, C, hV⟩ | ⟨p, hpA, ε, hε, C, hV, hT⟩
  · rcases hε with rfl | rfl
    · -- ε = 1: translate B := A.image (· + C) so ∀ x ∈ B, 2 * x ∈ B!
      let B := A.image (fun x => x + C)
      have hBcard : #B = #A := Finset.card_image_of_injective A (fun a b h => by linear_combination h)
      have hvB : IsValidMod B := isValidMod_translate hv C
      have hclosed : ∀ x ∈ B, 2 * x ∈ B := by
        intro x hx
        rcases Finset.mem_image.1 hx with ⟨a, haA, rfl⟩
        exact Finset.mem_image.2 ⟨2 * 1 * a + C, hV a haA, by ring⟩
      -- Every two distinct nonempty subsets of B have distinct sums in ZMod N!
      have hinj : Set.InjOn (fun S : Finset (ZMod N) => ∑ x ∈ S, x)
          ((B.powerset.erase ∅) : Set (Finset (ZMod N))) := by
        intro S1 hS1 S2 hS2 hsum
        rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_powerset] at hS1 hS2
        by_cases hceq : #S1 = #S2
        · exact Finset.val_injective (multiset_eq_of_valid hvB S1.val
            (fun x hx => hS1.2 hx) S2 hS2.2 (by rw [Finset.card_val, hceq])
            (by rw [finset_val_sum]; exact hsum))
        · exfalso
          rcases lt_or_gt_of_ne hceq with hlt | hgt
          · have hne1 : S1.val ≠ 0 := by intro h; exact hS1.1 (Finset.val_eq_zero.1 h)
            obtain ⟨P, hPB, hPc, hPs, hPnd⟩ := multiset_split_of_two_closed hodd hclosed
              (#S2 - #S1) (by omega) S1.val (fun x hx => hS1.2 hx) hne1
            have hmeq := multiset_eq_of_valid hvB P hPB S2 hS2.2
              (by rw [hPc, Finset.card_val]; omega)
              (by rw [hPs, finset_val_sum]; exact hsum)
            exact hPnd (hmeq ▸ S2.nodup)
          · have hne2 : S2.val ≠ 0 := by intro h; exact hS2.1 (Finset.val_eq_zero.1 h)
            obtain ⟨P, hPB, hPc, hPs, hPnd⟩ := multiset_split_of_two_closed hodd hclosed
              (#S1 - #S2) (by omega) S2.val (fun x hx => hS2.2 hx) hne2
            have hmeq := multiset_eq_of_valid hvB P hPB S1 hS1.2
              (by rw [hPc, Finset.card_val]; omega)
              (by rw [hPs, finset_val_sum]; exact hsum.symm)
            exact hPnd (hmeq ▸ S1.nodup)
      have hcard_er : #(B.powerset.erase ∅) = 2 ^ #A - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_powerset.2 (Finset.empty_subset B)),
          Finset.card_powerset, hBcard]
      have hleN : #(B.powerset.erase ∅) ≤ N := by
        calc #(B.powerset.erase ∅)
            = #((B.powerset.erase ∅).image fun S => ∑ x ∈ S, x) :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ Fintype.card (ZMod N) := Finset.card_le_univ _
          _ = N := ZMod.card N
      have hpos : 1 ≤ 2 ^ #A := Nat.one_le_two_pow
      omega
    · -- ε = -1: every x ∈ A satisfies 3 * x = C, contradicting cyclic_three_torsion_le_three!
      exfalso
      have hsub : A ⊆ A.filter (fun x => 3 * x = C) := fun x hx =>
        Finset.mem_filter.2 ⟨hx, vertex_induced_neg_fixed hodd hv (Finset.Subset.refl A) hV hx (hV x hx)⟩
      have hle3 : #A ≤ 3 := le_trans (Finset.card_le_card hsub) (cyclic_three_torsion_le_three hodd A C)
      omega
  · -- Outlier p ∈ A: S and T are disjoint subsets of A of size #A - 1 each => 2*(#A - 1) ≤ #A, contradicting #A ≥ 4!
    exfalso
    let W' := A.erase p
    let S := W'.image fun x => 2 * ε * x + C
    let T := W'.image fun y => 4 * ε * y + C - 2 * ε * p
    have hdj := outlier_disjoint_S_T (C := C) hodd hv (Finset.erase_subset p A) (Finset.erase_subset p A)
      hpA (Finset.notMem_erase p A) hε
    have hSA : S ⊆ A := fun g hg => by rcases Finset.mem_image.1 hg with ⟨x, hx, rfl⟩; exact hV x hx
    have hTA : T ⊆ A := fun g hg => by rcases Finset.mem_image.1 hg with ⟨x, hx, rfl⟩; exact hT x hx
    have hSc : #S = #W' := Finset.card_image_of_injective W' (fun a b h =>
      mul_two_eps_cancel hodd hε (by linear_combination h))
    have hTc : #T = #W' := Finset.card_image_of_injective W' (fun a b h =>
      mul_two_cancel hodd (mul_two_eps_cancel hodd hε (by linear_combination h)))
    have hle : #S + #T ≤ #A := by
      rw [← Finset.card_union_of_disjoint hdj]
      exact Finset.card_le_card (Finset.union_subset hSA hTA)
    have hW'c : #W' = #A - 1 := Finset.card_erase_of_mem hpA
    omega

/-! ### Section 6: Sharpened `U`-Gap Theorem (`n ≥ 7`, `U_ord = 0 ∨ #A ≤ U_ord`) -/

/-- Greedy extraction of an `L`-clique inside any `S ⊆ A` by deleting 1 endpoint per `U`-edge. -/
private lemma exists_L_clique_of_sdiff_U {N : ℕ} (A : Finset (ZMod N)) :
    ∀ S : Finset (ZMod N), S ⊆ A →
      ∃ W : Finset (ZMod N), W ⊆ S ∧
        (∀ x ∈ W, ∀ y ∈ W, x ≠ y → ∃ u ∈ A, ∃ v ∈ A, 2 * (x - y) = u - v) ∧
        2 * #S ≤ 2 * #W + #(S.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) := by
  classical
  let isU : ZMod N × ZMod N → Prop := fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v
  intro S
  induction hk : #(S.offDiag.filter isU) using Nat.strong_induction_on generalizing S with
  | _ k ih =>
    intro hSA
    by_cases hk0 : k = 0
    · refine ⟨S, Finset.Subset.refl S, ?_, by omega⟩
      intro x hx y hy hxy
      by_contra hno
      have hmem : (x, y) ∈ S.offDiag.filter isU :=
        Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hx, hy, hxy⟩, hno⟩
      have : 0 < #(S.offDiag.filter isU) := Finset.card_pos.2 ⟨(x, y), hmem⟩
      omega
    · obtain ⟨⟨x, y⟩, hxy_mem⟩ := Finset.card_pos.1 (by omega : 0 < #(S.offDiag.filter isU))
      have hxyO := (Finset.mem_filter.1 hxy_mem).1
      have hxyU := (Finset.mem_filter.1 hxy_mem).2
      rcases Finset.mem_offDiag.1 hxyO with ⟨hxS, hyS, hxy⟩
      have hyx_mem : (y, x) ∈ S.offDiag.filter isU := by
        refine Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hyS, hxS, hxy.symm⟩, ?_⟩
        rintro ⟨u, hu, v, hv, heq⟩
        exact hxyU ⟨v, hv, u, hu, by linear_combination -heq⟩
      let S' := S.erase x
      have hsub : S'.offDiag.filter isU ⊆ ((S.offDiag.filter isU).erase (x, y)).erase (y, x) := by
        intro p hp
        rcases Finset.mem_filter.1 hp with ⟨hpO, hpU⟩
        rcases Finset.mem_offDiag.1 hpO with ⟨h1, h2, hne⟩
        have h1ne : p.1 ≠ x := (Finset.mem_erase.1 h1).1
        have h2ne : p.2 ≠ x := (Finset.mem_erase.1 h2).1
        refine Finset.mem_erase.2 ⟨fun h => h2ne (congrArg Prod.snd h),
          Finset.mem_erase.2 ⟨fun h => h1ne (congrArg Prod.fst h),
            Finset.mem_filter.2 ⟨Finset.mem_offDiag.2
              ⟨Finset.mem_of_mem_erase h1, Finset.mem_of_mem_erase h2, hne⟩, hpU⟩⟩⟩
      have hne_pair : (y, x) ≠ (x, y) := fun h => hxy (Prod.mk.inj h).1.symm
      have hcard_lt : #(S'.offDiag.filter isU) + 2 ≤ k := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hne_pair, hyx_mem⟩),
          Finset.card_erase_of_mem hxy_mem, hk] at h1
        have h2 : 2 ≤ k := by
          have : ({(x, y), (y, x)} : Finset (ZMod N × ZMod N)) ⊆ S.offDiag.filter isU := by
            intro p hp; simp at hp; rcases hp with rfl | rfl <;> assumption
          have hc := Finset.card_le_card this
          rw [Finset.card_pair hne_pair.symm, hk] at hc; exact hc
        omega
      obtain ⟨W, hWS', hWL, hWbound⟩ := ih #(S'.offDiag.filter isU) (by omega) S' rfl
        ((Finset.erase_subset x S).trans hSA)
      refine ⟨W, hWS'.trans (Finset.erase_subset x S), hWL, ?_⟩
      have hS'c : #S' + 1 = #S := by
        rw [Finset.card_erase_of_mem hxS]
        have : 1 ≤ #S := Finset.card_pos.2 ⟨x, hxS⟩
        omega
      omega

/-- Given a `U`-edge `(p, q)` with `0 < U_ord < #A` and `7 ≤ #A`, extract an `L`-clique `W'`
of common `L`-neighbors of `p, q` with `3 ≤ #W'` and `#A ≤ 2 * #W' + 1`. -/
private lemma exists_large_common_L_clique {N : ℕ} (hodd : N % 2 = 1) {A : Finset (ZMod N)}
    (hn7 : 7 ≤ #A)
    (hUpos : 0 < #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v))
    (hUlt : #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) < #A) :
    ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ (¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p - q) = u - v) ∧
      ∃ W' : Finset (ZMod N), W' ⊆ A ∧ p ∉ W' ∧ q ∉ W' ∧ 3 ≤ #W' ∧ #A ≤ 2 * #W' + 1 ∧
        (∀ x ∈ W', ∀ y ∈ W', x ≠ y → ∃ u ∈ A, ∃ v ∈ A, 2 * (x - y) = u - v) ∧
        (∀ x ∈ W', (∃ u ∈ A, ∃ v ∈ A, 2 * (x - p) = u - v) ∧
                   (∃ u ∈ A, ∃ v ∈ A, 2 * (x - q) = u - v)) := by
  classical
  have : NeZero N := ⟨by omega⟩
  let isL : ZMod N → ZMod N → Prop := fun x y => ∃ u ∈ A, ∃ v ∈ A, 2 * (x - y) = u - v
  let isU : ZMod N × ZMod N → Prop := fun e => ¬ isL e.1 e.2
  let Uset := A.offDiag.filter isU
  obtain ⟨⟨p, q⟩, hpq_mem⟩ := Finset.card_pos.1 hUpos
  have hpqO := (Finset.mem_filter.1 hpq_mem).1
  have hpqU : ¬ isL p q := (Finset.mem_filter.1 hpq_mem).2
  rcases Finset.mem_offDiag.1 hpqO with ⟨hpA, hqA, hpq⟩
  have hqpU : ¬ isL q p := fun h => hpqU (isLEdge_symm h)
  let R := (A.erase p).erase q
  have hRcard : #R = #A - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hpq.symm, hqA⟩), Finset.card_erase_of_mem hpA]; omega
  let Npq := R.filter fun x => isL x p ∧ isL x q
  let Bad := R \ Npq
  have hNB : #Npq + #Bad = #R := by
    have hsub : Npq ⊆ R := Finset.filter_subset _ _
    rw [Finset.card_sdiff, Finset.inter_eq_left.2 hsub]
    have := Finset.card_le_card hsub; omega
  -- Disjoint pieces of Uset: E0 = {(p,q),(q,p)}, E1 = edges between Bad and {p,q}, E2 = Npq.offDiag ∩ Uset
  let E0 : Finset (ZMod N × ZMod N) := {(p, q), (q, p)}
  let E1a := Bad.image fun x => if isL x p then (x, q) else (x, p)
  let E1b := Bad.image fun x => if isL x p then (q, x) else (p, x)
  let E2 := Npq.offDiag.filter isU
  have hE0sub : E0 ⊆ Uset := by
    intro e he; simp [E0] at he; rcases he with rfl | rfl
    · exact hpq_mem
    · exact Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hqA, hpA, hpq.symm⟩, hqpU⟩
  have hBad_mem : ∀ x ∈ Bad, x ∈ A ∧ x ≠ p ∧ x ≠ q ∧ (¬ isL x p ∨ ¬ isL x q) := by
    intro x hx
    rcases Finset.mem_sdiff.1 hx with ⟨hxR, hxN⟩
    have hxq : x ≠ q := (Finset.mem_erase.1 hxR).1
    have hxp : x ≠ p := (Finset.mem_erase.1 (Finset.mem_erase.1 hxR).2).1
    have hxA : x ∈ A := (Finset.mem_erase.1 (Finset.mem_erase.1 hxR).2).2
    have hnot : ¬ (isL x p ∧ isL x q) := fun h => hxN (Finset.mem_filter.2 ⟨hxR, h⟩)
    refine ⟨hxA, hxp, hxq, ?_⟩
    by_cases hp : isL x p
    · exact Or.inr (fun hq => hnot ⟨hp, hq⟩)
    · exact Or.inl hp
  have hE1asub : E1a ⊆ Uset := by
    intro e he; rcases Finset.mem_image.1 he with ⟨x, hx, rfl⟩
    rcases hBad_mem x hx with ⟨hxA, hxp, hxq, hU⟩
    by_cases hxpL : isL x p
    · rw [if_pos hxpL]
      exact Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hxA, hqA, hxq⟩, hU.resolve_left (not_not.2 hxpL)⟩
    · rw [if_neg hxpL]
      exact Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hxA, hpA, hxp⟩, hxpL⟩
  have hE1bsub : E1b ⊆ Uset := by
    intro e he; rcases Finset.mem_image.1 he with ⟨x, hx, rfl⟩
    rcases hBad_mem x hx with ⟨hxA, hxp, hxq, hU⟩
    by_cases hxpL : isL x p
    · rw [if_pos hxpL]
      exact Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hqA, hxA, hxq.symm⟩,
        fun h => hU.resolve_left (not_not.2 hxpL) (isLEdge_symm h)⟩
    · rw [if_neg hxpL]
      exact Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hpA, hxA, hxp.symm⟩,
        fun h => hxpL (isLEdge_symm h)⟩
  have hE2sub : E2 ⊆ Uset := by
    intro e he; rcases Finset.mem_filter.1 he with ⟨heO, heU⟩
    rcases Finset.mem_offDiag.1 heO with ⟨h1, h2, hne⟩
    have hRsub : Npq ⊆ A := (Finset.filter_subset _ _).trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
    exact Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hRsub h1, hRsub h2, hne⟩, heU⟩
  have hE0c : #E0 = 2 := Finset.card_pair (fun h => hpq (Prod.mk.inj h).1)
  have hE1ac : #E1a = #Bad := by
    apply Finset.card_image_of_injOn
    intro x _ y _ hxy
    by_cases hx : isL x p <;> by_cases hy : isL y p <;>
      simp [hx, hy] at hxy <;> first | exact hxy | exact hxy.1
  have hE1bc : #E1b = #Bad := by
    apply Finset.card_image_of_injOn
    intro x _ y _ hxy
    by_cases hx : isL x p <;> by_cases hy : isL y p <;>
      simp [hx, hy] at hxy <;> first | exact hxy | exact hxy.2
  -- Pairwise disjointness of E0, E1a, E1b, E2
  have hdj_0_1a : Disjoint E0 E1a := by
    rw [Finset.disjoint_left]; intro e he0 he1
    rcases Finset.mem_image.1 he1 with ⟨x, hx, rfl⟩
    rcases hBad_mem x hx with ⟨_, hxp, hxq, _⟩
    by_cases hxpL : isL x p
    · rw [if_pos hxpL] at he0
      simp only [E0, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at he0
      rcases he0 with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hxp h1
      · exact hxq h1
    · rw [if_neg hxpL] at he0
      simp only [E0, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at he0
      rcases he0 with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hxp h1
      · exact hxq h1
  have hdj_0_1b : Disjoint E0 E1b := by
    rw [Finset.disjoint_left]; intro e he0 he1
    rcases Finset.mem_image.1 he1 with ⟨x, hx, rfl⟩
    rcases hBad_mem x hx with ⟨_, hxp, hxq, _⟩
    by_cases hxpL : isL x p
    · rw [if_pos hxpL] at he0
      simp only [E0, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at he0
      rcases he0 with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact hxq h2
      · exact hxp h2
    · rw [if_neg hxpL] at he0
      simp only [E0, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at he0
      rcases he0 with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact hxq h2
      · exact hxp h2
  have hdj_1a_1b : Disjoint E1a E1b := by
    rw [Finset.disjoint_left]; intro e he1 he2
    rcases Finset.mem_image.1 he1 with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.1 he2 with ⟨y, hy, heq⟩
    rcases hBad_mem x hx with ⟨_, hxp, hxq, _⟩
    by_cases hxpL : isL x p <;> by_cases hypL : isL y p <;>
      simp [hxpL, hypL] at heq <;>
      first | exact hxp heq.1.symm | exact hxq heq.1.symm
  have hNpq_no_pq : ∀ x ∈ Npq, x ≠ p ∧ x ≠ q := fun x hx => by
    have hxR := (Finset.mem_filter.1 hx).1
    exact ⟨(Finset.mem_erase.1 (Finset.mem_erase.1 hxR).2).1, (Finset.mem_erase.1 hxR).1⟩
  have hdj_2_rest : Disjoint (E0 ∪ E1a ∪ E1b) E2 := by
    rw [Finset.disjoint_left]; intro e he1 he2
    rcases Finset.mem_offDiag.1 (Finset.mem_filter.1 he2).1 with ⟨h1, h2, _⟩
    have h1pq := hNpq_no_pq e.1 h1
    have h2pq := hNpq_no_pq e.2 h2
    rcases Finset.mem_union.1 he1 with he1 | he1
    · rcases Finset.mem_union.1 he1 with he0 | he1a
      · simp [E0] at he0; rcases he0 with rfl | rfl
        · exact h1pq.1 rfl
        · exact h1pq.2 rfl
      · rcases Finset.mem_image.1 he1a with ⟨x, _, rfl⟩
        by_cases hxpL : isL x p
        · rw [if_pos hxpL] at h2pq; exact h2pq.2 rfl
        · rw [if_neg hxpL] at h2pq; exact h2pq.1 rfl
    · rcases Finset.mem_image.1 he1 with ⟨x, _, rfl⟩
      by_cases hxpL : isL x p
      · rw [if_pos hxpL] at h1pq; exact h1pq.2 rfl
      · rw [if_neg hxpL] at h1pq; exact h1pq.1 rfl
  have hU_ge : 2 + 2 * #Bad + #E2 ≤ #Uset := by
    have hsub : E0 ∪ E1a ∪ E1b ∪ E2 ⊆ Uset :=
      Finset.union_subset (Finset.union_subset (Finset.union_subset hE0sub hE1asub) hE1bsub) hE2sub
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdj_2_rest,
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨hdj_0_1b, hdj_1a_1b⟩),
      Finset.card_union_of_disjoint hdj_0_1a, hE0c, hE1ac, hE1bc] at hc
    omega
  have hNpqA : Npq ⊆ A :=
    (Finset.filter_subset _ _).trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
  obtain ⟨W', hW'sub, hW'L, hW'bound⟩ := exists_L_clique_of_sdiff_U A Npq hNpqA
  refine ⟨p, hpA, q, hqA, hpq, hpqU, W', hW'sub.trans hNpqA,
    fun h => (hNpq_no_pq p (hW'sub h)).1 rfl,
    fun h => (hNpq_no_pq q (hW'sub h)).2 rfl,
    ?_, ?_, hW'L, fun x hx => (Finset.mem_filter.1 (hW'sub hx)).2⟩
  · -- 3 ≤ #W'
    change #Uset < #A at hUlt
    change 2 * #Npq ≤ 2 * #W' + #E2 at hW'bound
    omega
  · -- #A ≤ 2 * #W' + 1
    change #Uset < #A at hUlt
    change 2 * #Npq ≤ 2 * #W' + #E2 at hW'bound
    omega

/-- Uniqueness of vertex-induced parameters on an `L`-triangle (size ≥ 3). -/
private lemma vertex_induced_unique_on_three {N : ℕ} (hodd : N % 2 = 1) {A W : Finset (ZMod N)}
    (hv : IsValidMod A) (hW3 : 3 ≤ #W)
    {ε1 C1 ε2 C2 : ZMod N} (hε1 : ε1 = 1 ∨ ε1 = -1) (hε2 : ε2 = 1 ∨ ε2 = -1)
    (hV1 : ∀ x ∈ W, 2 * ε1 * x + C1 ∈ A) (hV2 : ∀ x ∈ W, 2 * ε2 * x + C2 ∈ A) :
    ε1 = ε2 ∧ C1 = C2 := by
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (by omega : 0 < #W)
  have hc2 : 2 ≤ #(W.erase a) := by rw [Finset.card_erase_of_mem ha]; omega
  obtain ⟨b, hb1, c, hc1, hbc⟩ := Finset.one_lt_card.1 (by omega : 1 < #(W.erase a))
  have hb : b ∈ W := (Finset.mem_erase.1 hb1).2
  have hc : c ∈ W := (Finset.mem_erase.1 hc1).2
  have hab : a ≠ b := (Finset.mem_erase.1 hb1).1.symm
  have hac : a ≠ c := (Finset.mem_erase.1 hc1).1.symm
  by_cases heq : ε1 = ε2
  · subst heq
    have hdiff : (2 * ε1 * a + C1) - (2 * ε1 * b + C1) = (2 * ε1 * a + C2) - (2 * ε1 * b + C2) := by ring
    have hne : 2 * ε1 * a + C1 ≠ 2 * ε1 * b + C1 := fun h =>
      hab (mul_two_eps_cancel hodd hε1 (by linear_combination h))
    have hdi := diff_inj_of_valid hodd hv (hV1 a ha) (hV1 b hb) (hV2 a ha) (hV2 b hb) hne hdiff
    exact ⟨rfl, by linear_combination hdi.1⟩
  · exfalso
    have hneg : ε2 = -ε1 := by rcases hε1 with rfl | rfl <;> rcases hε2 with rfl | rfl <;> first | exact absurd rfl heq | ring
    subst hneg
    have hdiff1 : (2 * ε1 * a + C1) - (2 * ε1 * b + C1) = (2 * (-ε1) * b + C2) - (2 * (-ε1) * a + C2) := by ring
    have hne1 : 2 * ε1 * a + C1 ≠ 2 * ε1 * b + C1 := fun h =>
      hab (mul_two_eps_cancel hodd hε1 (by linear_combination h))
    have hdi1 := diff_inj_of_valid hodd hv (hV1 a ha) (hV1 b hb) (hV2 b hb) (hV2 a ha) hne1 hdiff1
    have hdiff2 : (2 * ε1 * a + C1) - (2 * ε1 * c + C1) = (2 * (-ε1) * c + C2) - (2 * (-ε1) * a + C2) := by ring
    have hne2 : 2 * ε1 * a + C1 ≠ 2 * ε1 * c + C1 := fun h =>
      hac (mul_two_eps_cancel hodd hε1 (by linear_combination h))
    have hdi2 := diff_inj_of_valid hodd hv (hV1 a ha) (hV1 c hc) (hV2 c hc) (hV2 a ha) hne2 hdiff2
    exact hbc (mul_two_eps_cancel hodd hε1 (by linear_combination hdi1.1 - hdi2.1))

/-- An `L`-triangle cannot simultaneously be vertex-induced and have a Type-1 outlier. -/
private lemma not_vertex_and_outlier_on_three {N : ℕ} (hodd : N % 2 = 1) {A : Finset (ZMod N)}
    (hv : IsValidMod A) {p a b : ZMod N}
    (_hp : p ∈ A) (_ha : a ∈ A) (_hb : b ∈ A) (hpa : p ≠ a) (_hpb : p ≠ b) (hab : a ≠ b)
    {ε1 C1 ε2 C2 : ZMod N} (hε1 : ε1 = 1 ∨ ε1 = -1) (hε2 : ε2 = 1 ∨ ε2 = -1)
    (hV1 : 2 * ε1 * a + C1 ∈ A ∧ 2 * ε1 * b + C1 ∈ A)
    (hT1 : 4 * ε1 * a + C1 - 2 * ε1 * p ∈ A ∧ 4 * ε1 * b + C1 - 2 * ε1 * p ∈ A)
    (hV2 : 2 * ε2 * p + C2 ∈ A ∧ 2 * ε2 * a + C2 ∈ A ∧ 2 * ε2 * b + C2 ∈ A) : False := by
  by_cases heq : ε1 = ε2
  · subst heq
    have hdiff : (2 * ε1 * a + C1) - (2 * ε1 * b + C1) = (2 * ε1 * a + C2) - (2 * ε1 * b + C2) := by ring
    have hne : 2 * ε1 * a + C1 ≠ 2 * ε1 * b + C1 := fun h =>
      hab (mul_two_eps_cancel hodd hε1 (by linear_combination h))
    have hdi := diff_inj_of_valid hodd hv hV1.1 hV1.2 hV2.2.1 hV2.2.2 hne hdiff
    have hC : C1 = C2 := by linear_combination hdi.1
    subst hC
    -- Now (2*ε1*p + C1) + (4*ε1*a + C1 - 2*ε1*p) = 2 * (2*ε1*a + C1) (3-AP!)
    have h3ap : (2 * ε1 * p + C1) + (4 * ε1 * a + C1 - 2 * ε1 * p) = 2 * (2 * ε1 * a + C1) := by ring
    have h := no_3ap_of_valid_odd hodd hv hV2.1 hT1.1 hV1.1 h3ap
    exact hpa (mul_two_eps_cancel hodd hε1 (by linear_combination h.1))
  · have hneg : ε2 = -ε1 := by rcases hε1 with rfl | rfl <;> rcases hε2 with rfl | rfl <;> first | exact absurd rfl heq | ring
    subst hneg
    have hdiff : (2 * ε1 * a + C1) - (2 * ε1 * b + C1) = (2 * (-ε1) * b + C2) - (2 * (-ε1) * a + C2) := by ring
    have hne : 2 * ε1 * a + C1 ≠ 2 * ε1 * b + C1 := fun h =>
      hab (mul_two_eps_cancel hodd hε1 (by linear_combination h))
    have hdi := diff_inj_of_valid hodd hv hV1.1 hV1.2 hV2.2.2 hV2.2.1 hne hdiff
    -- So 2*ε1*a + C1 = 2*(-ε1)*b + C2 and 2*ε1*b + C1 = 2*(-ε1)*a + C2.
    -- Compare 2*ε1*(p - a): (2*ε1*a+C1) - t(a) = (2*(-ε1)*a+C2) - (2*(-ε1)*p+C2)!
    have hdiff2 : (2 * ε1 * a + C1) - (4 * ε1 * a + C1 - 2 * ε1 * p) =
        (2 * (-ε1) * a + C2) - (2 * (-ε1) * p + C2) := by ring
    have hne2 : 2 * ε1 * a + C1 ≠ 4 * ε1 * a + C1 - 2 * ε1 * p := fun h =>
      hpa (mul_two_eps_cancel hodd hε1 (by linear_combination h))
    have hdi2 := diff_inj_of_valid hodd hv hV1.1 hT1.1 hV2.2.1 hV2.1 hne2 hdiff2
    -- hdi2.1: 2*ε1*a + C1 = 2*(-ε1)*a + C2 = 2*ε1*b + C1 => a = b!
    exact hab (mul_two_eps_cancel hodd hε1 (by linear_combination hdi2.1 - hdi.2))

/-- Uniqueness of the outlier (and parameters) on an `L`-triangle. -/
private lemma outlier_unique_on_three {N : ℕ} (hodd : N % 2 = 1) {A : Finset (ZMod N)}
    (hv : IsValidMod A) {p1 p2 c : ZMod N}
    (hp1 : p1 ∈ A) (hp2 : p2 ∈ A) (hc : c ∈ A)
    (h12 : p1 ≠ p2) (h1c : p1 ≠ c) (h2c : p2 ≠ c)
    {ε1 C1 ε2 C2 : ZMod N} (hε1 : ε1 = 1 ∨ ε1 = -1) (hε2 : ε2 = 1 ∨ ε2 = -1)
    (hV1 : 2 * ε1 * p2 + C1 ∈ A ∧ 2 * ε1 * c + C1 ∈ A)
    (hT1 : 4 * ε1 * p2 + C1 - 2 * ε1 * p1 ∈ A ∧ 4 * ε1 * c + C1 - 2 * ε1 * p1 ∈ A)
    (hV2 : 2 * ε2 * p1 + C2 ∈ A ∧ 2 * ε2 * c + C2 ∈ A)
    (hT2 : 4 * ε2 * p1 + C2 - 2 * ε2 * p2 ∈ A ∧ 4 * ε2 * c + C2 - 2 * ε2 * p2 ∈ A) : False := by
  -- Edge (p2, c): 2*(p2-c) has diff s1(p2)-s1(c) (eps1) and s2(c)-t2(c) (eps2)!
  -- Edge (p1, p2): 2*(p1-p2) has diff s1(p2)-t1(p2) (eps1) and t2(p1)-s2(p1) (eps2)!
  by_cases heq : ε1 = ε2
  · subst heq
    have hdiff_2c : (2 * ε1 * p2 + C1) - (2 * ε1 * c + C1) =
        (2 * ε1 * c + C2) - (4 * ε1 * c + C2 - 2 * ε1 * p2) := by ring
    have hne_2c : 2 * ε1 * p2 + C1 ≠ 2 * ε1 * c + C1 := fun h =>
      h2c (mul_two_eps_cancel hodd hε1 (by linear_combination h))
    have hdi_2c := diff_inj_of_valid hodd hv hV1.1 hV1.2 hV2.2 hT2.2 hne_2c hdiff_2c
    have hdiff_12 : (2 * ε1 * p2 + C1) - (4 * ε1 * p2 + C1 - 2 * ε1 * p1) =
        (4 * ε1 * p1 + C2 - 2 * ε1 * p2) - (2 * ε1 * p1 + C2) := by ring
    have hne_12 : 2 * ε1 * p2 + C1 ≠ 4 * ε1 * p2 + C1 - 2 * ε1 * p1 := fun h =>
      h12 (mul_two_eps_cancel hodd hε1 (by linear_combination h))
    have hdi_12 := diff_inj_of_valid hodd hv hV1.1 hT1.1 hT2.1 hV2.1 hne_12 hdiff_12
    -- From hdi_2c.1: 2*ε1*p2 + C1 = 2*ε1*c + C2; from hdi_12.1: 2*ε1*p2 + C1 = 4*ε1*p1 + C2 - 2*ε1*p2
    -- => c + p2 = 2*p1 (3-AP!)
    have h3ap : c + p2 = 2 * p1 := mul_two_eps_cancel hodd hε1 (by linear_combination hdi_12.1 - hdi_2c.1)
    have h := no_3ap_of_valid_odd hodd hv hc hp2 hp1 h3ap
    exact h1c h.1.symm
  · have hneg : ε2 = -ε1 := by rcases hε1 with rfl | rfl <;> rcases hε2 with rfl | rfl <;> first | exact absurd rfl heq | ring
    subst hneg
    have hdiff_2c : (2 * ε1 * p2 + C1) - (2 * ε1 * c + C1) =
        (4 * (-ε1) * c + C2 - 2 * (-ε1) * p2) - (2 * (-ε1) * c + C2) := by ring
    have hne_2c : 2 * ε1 * p2 + C1 ≠ 2 * ε1 * c + C1 := fun h =>
      h2c (mul_two_eps_cancel hodd hε1 (by linear_combination h))
    have hdi_2c := diff_inj_of_valid hodd hv hV1.1 hV1.2 hT2.2 hV2.2 hne_2c hdiff_2c
    have hdiff_12 : (2 * ε1 * p2 + C1) - (4 * ε1 * p2 + C1 - 2 * ε1 * p1) =
        (2 * (-ε1) * p1 + C2) - (4 * (-ε1) * p1 + C2 - 2 * (-ε1) * p2) := by ring
    have hne_12 : 2 * ε1 * p2 + C1 ≠ 4 * ε1 * p2 + C1 - 2 * ε1 * p1 := fun h =>
      h12 (mul_two_eps_cancel hodd hε1 (by linear_combination h))
    have hdi_12 := diff_inj_of_valid hodd hv hV1.1 hT1.1 hV2.1 hT2.1 hne_12 hdiff_12
    -- hdi_2c.1: 2*ε1*p2 + C1 = -4*ε1*c + C2 + 2*ε1*p2 => C1 = C2 - 4*ε1*c
    -- hdi_12.1: 2*ε1*p2 + C1 = -2*ε1*p1 + C2 => 2*ε1*p2 - 4*ε1*c = -2*ε1*p1 => p1 + p2 = 2*c (3-AP!)
    have h3ap : p1 + p2 = 2 * c := mul_two_eps_cancel hodd hε1 (by linear_combination hdi_12.1 - hdi_2c.1)
    have h := no_3ap_of_valid_odd hodd hv hp1 hp2 hc h3ap
    exact h12 (by rw [h.1, h.2])

/-- Core dichotomy on a `U`-edge `(p, q)` with an `L`-clique `W'` (`#W' ≥ 3`) of common `L`-neighbors:
WLOG `W' ∪ {q}` is vertex-induced `(ε, C)` and `p` is a Type-1 outlier of `W' ∪ {p}` with the same `(ε, C)`. -/
private lemma clique_dichotomy_of_U_edge {N : ℕ} (hodd : N % 2 = 1) {A W' : Finset (ZMod N)}
    (hv : IsValidMod A) (hW'A : W' ⊆ A) (hW'3 : 3 ≤ #W')
    {p q : ZMod N} (hpA : p ∈ A) (hqA : q ∈ A) (hpq : p ≠ q) (hpW : p ∉ W') (hqW : q ∉ W')
    (hpqU : ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p - q) = u - v)
    (hW'L : ∀ x ∈ W', ∀ y ∈ W', x ≠ y → ∃ u ∈ A, ∃ v ∈ A, 2 * (x - y) = u - v)
    (hW'pq : ∀ x ∈ W', (∃ u ∈ A, ∃ v ∈ A, 2 * (x - p) = u - v) ∧
                       (∃ u ∈ A, ∃ v ∈ A, 2 * (x - q) = u - v)) :
    ∃ p' q' : ZMod N, ((p' = p ∧ q' = q) ∨ (p' = q ∧ q' = p)) ∧
      ∃ ε : ZMod N, (ε = 1 ∨ ε = -1) ∧ ∃ C : ZMod N,
        (∀ x ∈ insert q' W', 2 * ε * x + C ∈ A) ∧
        (∀ x ∈ W', 4 * ε * x + C - 2 * ε * p' ∈ A) := by
  classical
  -- Step 1: Prove W' itself MUST be vertex-induced (cannot have an outlier r ∈ W')!
  have hW'_vertex : ∃ ε : ZMod N, (ε = 1 ∨ ε = -1) ∧ ∃ C : ZMod N, ∀ x ∈ W', 2 * ε * x + C ∈ A := by
    rcases L_clique_class hodd hv W' hW'A hW'3 hW'L with hV | ⟨r, hrW', ε, hε, C, hV, hT⟩
    · exact hV
    · exfalso
      -- Apply L_clique_class to W_p = insert p W' and W_q = insert q W'
      let Wp := insert p W'
      let Wq := insert q W'
      have hWpL : ∀ x ∈ Wp, ∀ y ∈ Wp, x ≠ y → ∃ u ∈ A, ∃ v ∈ A, 2 * (x - y) = u - v := by
        intro x hx y hy hxy
        rcases Finset.mem_insert.1 hx with rfl | hx' <;> rcases Finset.mem_insert.1 hy with rfl | hy'
        · exact absurd rfl hxy
        · exact isLEdge_symm (hW'pq y hy').1
        · exact (hW'pq x hx').1
        · exact hW'L x hx' y hy' hxy
      have hWqL : ∀ x ∈ Wq, ∀ y ∈ Wq, x ≠ y → ∃ u ∈ A, ∃ v ∈ A, 2 * (x - y) = u - v := by
        intro x hx y hy hxy
        rcases Finset.mem_insert.1 hx with rfl | hx' <;> rcases Finset.mem_insert.1 hy with rfl | hy'
        · exact absurd rfl hxy
        · exact isLEdge_symm (hW'pq y hy').2
        · exact (hW'pq x hx').2
        · exact hW'L x hx' y hy' hxy
      have hWpc : 3 ≤ #Wp := by rw [Finset.card_insert_of_notMem hpW]; omega
      have hWqc : 3 ≤ #Wq := by rw [Finset.card_insert_of_notMem hqW]; omega
      obtain ⟨a, ha1, b, hb1, hab⟩ := Finset.one_lt_card.1 (by
        rw [Finset.card_erase_of_mem hrW']; omega : 1 < #(W'.erase r))
      have haW' : a ∈ W' := (Finset.mem_erase.1 ha1).2
      have hbW' : b ∈ W' := (Finset.mem_erase.1 hb1).2
      have hra : r ≠ a := (Finset.mem_erase.1 ha1).1.symm
      have hrb : r ≠ b := (Finset.mem_erase.1 hb1).1.symm
      -- Helper: any L-clique W_ext containing W' must have r as its outlier with (ε', C') matching (ε, C) on {a, b}, so its new vertex x has 2*ε'*x + C' ∈ A!
      have force_ext : ∀ {z : ZMod N}, z ∈ A → z ∉ W' →
          (∀ x ∈ insert z W', ∀ y ∈ insert z W', x ≠ y → ∃ u ∈ A, ∃ v ∈ A, 2 * (x - y) = u - v) →
          ∃ ε' : ZMod N, (ε' = 1 ∨ ε' = -1) ∧ ∃ C' : ZMod N,
            (∀ x ∈ (insert z W').erase r, 2 * ε' * x + C' ∈ A) ∧
            (∀ x ∈ (insert z W').erase r, 4 * ε' * x + C' - 2 * ε' * r ∈ A) := by
        intro z hzA hzW' hWzL
        have hWzc : 3 ≤ #(insert z W') := by rw [Finset.card_insert_of_notMem hzW']; omega
        rcases L_clique_class hodd hv (insert z W') (Finset.insert_subset hzA hW'A) hWzc hWzL with
          ⟨ε', hε', C', hV'⟩ | ⟨r', hr'W, ε', hε', C', hV', hT'⟩
        · exact absurd (not_vertex_and_outlier_on_three hodd hv (hW'A hrW') (hW'A haW') (hW'A hbW')
            hra hrb hab hε hε' ⟨hV a ha1, hV b hb1⟩ ⟨hT a ha1, hT b hb1⟩
            ⟨hV' r (Finset.mem_insert_of_mem hrW'), hV' a (Finset.mem_insert_of_mem haW'),
             hV' b (Finset.mem_insert_of_mem hbW')⟩) id
        · by_cases hrr' : r' = r
          · subst hrr'; exact ⟨ε', hε', C', hV', hT'⟩
          · exfalso
            -- r' ≠ r: if r' ∈ {a, b}, say r' = a, then {r, a, b} has two distinct outliers r and a!
            -- If r' ∉ {a, b}, then {r, a, b} ⊆ (insert z W').erase r', so {r, a, b} is vertex-induced!
            by_cases hr'a : r' = a
            · subst r'
              exact outlier_unique_on_three hodd hv (hW'A hrW') (hW'A haW') (hW'A hbW')
                hra hrb hab hε hε' ⟨hV a ha1, hV b hb1⟩ ⟨hT a ha1, hT b hb1⟩
                ⟨hV' r (Finset.mem_erase.2 ⟨hra, Finset.mem_insert_of_mem hrW'⟩),
                 hV' b (Finset.mem_erase.2 ⟨hab.symm, Finset.mem_insert_of_mem hbW'⟩)⟩
                ⟨hT' r (Finset.mem_erase.2 ⟨hra, Finset.mem_insert_of_mem hrW'⟩),
                 hT' b (Finset.mem_erase.2 ⟨hab.symm, Finset.mem_insert_of_mem hbW'⟩)⟩
            by_cases hr'b : r' = b
            · subst r'
              exact outlier_unique_on_three hodd hv (hW'A hrW') (hW'A hbW') (hW'A haW')
                hrb hra hab.symm hε hε' ⟨hV b hb1, hV a ha1⟩ ⟨hT b hb1, hT a ha1⟩
                ⟨hV' r (Finset.mem_erase.2 ⟨hrb, Finset.mem_insert_of_mem hrW'⟩),
                 hV' a (Finset.mem_erase.2 ⟨hab, Finset.mem_insert_of_mem haW'⟩)⟩
                ⟨hT' r (Finset.mem_erase.2 ⟨hrb, Finset.mem_insert_of_mem hrW'⟩),
                 hT' a (Finset.mem_erase.2 ⟨hab, Finset.mem_insert_of_mem haW'⟩)⟩
            exact not_vertex_and_outlier_on_three hodd hv (hW'A hrW') (hW'A haW') (hW'A hbW')
              hra hrb hab hε hε' ⟨hV a ha1, hV b hb1⟩ ⟨hT a ha1, hT b hb1⟩
              ⟨hV' r (Finset.mem_erase.2 ⟨Ne.symm hrr', Finset.mem_insert_of_mem hrW'⟩),
               hV' a (Finset.mem_erase.2 ⟨Ne.symm hr'a, Finset.mem_insert_of_mem haW'⟩),
               hV' b (Finset.mem_erase.2 ⟨Ne.symm hr'b, Finset.mem_insert_of_mem hbW'⟩)⟩
      obtain ⟨εp, hεp, Cp, hVp, hTp⟩ := force_ext hpA hpW hWpL
      obtain ⟨εq, hεq, Cq, hVq, hTq⟩ := force_ext hqA hqW hWqL
      -- Both (εp, Cp) and (εq, Cq) agree with (ε, C) on outlier r + {a, b}!
      have param_eq : ∀ {ε' C' : ZMod N}, (ε' = 1 ∨ ε' = -1) →
          2 * ε' * a + C' ∈ A → 2 * ε' * b + C' ∈ A →
          4 * ε' * a + C' - 2 * ε' * r ∈ A → 4 * ε' * b + C' - 2 * ε' * r ∈ A →
          ε' = ε ∧ C' = C := by
        intro ε' C' hε' ha' hb' hta' htb'
        by_cases he : ε' = ε
        · subst he
          have hdiff : (2 * ε' * a + C') - (2 * ε' * b + C') = (2 * ε' * a + C) - (2 * ε' * b + C) := by ring
          have hne : 2 * ε' * a + C' ≠ 2 * ε' * b + C' := fun h =>
            hab (mul_two_eps_cancel hodd hε' (by linear_combination h))
          have hdi := diff_inj_of_valid hodd hv ha' hb' (hV a ha1) (hV b hb1) hne hdiff
          exact ⟨rfl, by linear_combination hdi.1⟩
        · exfalso
          have hneg : ε' = -ε := by rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> first | exact absurd rfl he | ring
          subst hneg
          have hdiff : (2 * ε * a + C) - (2 * ε * b + C) = (2 * (-ε) * b + C') - (2 * (-ε) * a + C') := by ring
          have hne : 2 * ε * a + C ≠ 2 * ε * b + C := fun h =>
            hab (mul_two_eps_cancel hodd hε (by linear_combination h))
          have hdi := diff_inj_of_valid hodd hv (hV a ha1) (hV b hb1) hb' ha' hne hdiff
          have hdiff2 : (2 * ε * a + C) - (4 * ε * a + C - 2 * ε * r) =
              (4 * (-ε) * a + C' - 2 * (-ε) * r) - (2 * (-ε) * a + C') := by ring
          have hne2 : 2 * ε * a + C ≠ 4 * ε * a + C - 2 * ε * r := fun h =>
            hra (mul_two_eps_cancel hodd hε (by linear_combination h))
          have hdi2 := diff_inj_of_valid hodd hv (hV a ha1) (hT a ha1) hta' ha' hne2 hdiff2
          -- hdi2.2: 4*ε*a + C - 2*ε*r = 2*(-ε)*a + C' = 2*ε*b + C => a + b = r? Wait: 2*(2*a - r) = 2*b => b + r = 2*a (3-AP!)
          have h3ap : b + r = 2 * a := mul_two_eps_cancel hodd hε (by linear_combination hdi.2 - hdi2.2)
          have h := no_3ap_of_valid_odd hodd hv (hW'A hbW') (hW'A hrW') (hW'A haW') h3ap
          exact hab h.1.symm
      have hp_eq := param_eq hεp
        (hVp a (Finset.mem_erase.2 ⟨hra.symm, Finset.mem_insert_of_mem haW'⟩))
        (hVp b (Finset.mem_erase.2 ⟨hrb.symm, Finset.mem_insert_of_mem hbW'⟩))
        (hTp a (Finset.mem_erase.2 ⟨hra.symm, Finset.mem_insert_of_mem haW'⟩))
        (hTp b (Finset.mem_erase.2 ⟨hrb.symm, Finset.mem_insert_of_mem hbW'⟩))
      have hq_eq := param_eq hεq
        (hVq a (Finset.mem_erase.2 ⟨hra.symm, Finset.mem_insert_of_mem haW'⟩))
        (hVq b (Finset.mem_erase.2 ⟨hrb.symm, Finset.mem_insert_of_mem hbW'⟩))
        (hTq a (Finset.mem_erase.2 ⟨hra.symm, Finset.mem_insert_of_mem haW'⟩))
        (hTq b (Finset.mem_erase.2 ⟨hrb.symm, Finset.mem_insert_of_mem hbW'⟩))
      rw [hp_eq.1, hp_eq.2] at hVp
      rw [hq_eq.1, hq_eq.2] at hVq
      have hspA : 2 * ε * p + C ∈ A := hVp p (Finset.mem_erase.2 ⟨fun h => hpW (h ▸ hrW'), Finset.mem_insert_self p W'⟩)
      have hsqA : 2 * ε * q + C ∈ A := hVq q (Finset.mem_erase.2 ⟨fun h => hqW (h ▸ hrW'), Finset.mem_insert_self q W'⟩)
      rcases hε with rfl | rfl
      · exact hpqU ⟨2 * 1 * p + C, hspA, 2 * 1 * q + C, hsqA, by ring⟩
      · exact hpqU ⟨2 * (-1) * q + C, hsqA, 2 * (-1) * p + C, hspA, by ring⟩
  -- Step 2: W' is vertex-induced (ε, C). Extend by p and by q via L_clique_extend_vertex!
  rcases hW'_vertex with ⟨ε, hε, C, hV⟩
  rcases L_clique_extend_vertex hodd hv hW'A hW'3 hε hV hpA hpW
      (fun x hx => isLEdge_symm (hW'pq x hx).1) with hpV | hpT
  · rcases L_clique_extend_vertex hodd hv hW'A hW'3 hε hV hqA hqW
        (fun x hx => isLEdge_symm (hW'pq x hx).2) with hqV | hqT
    · exfalso
      rcases hε with rfl | rfl
      · exact hpqU ⟨2 * 1 * p + C, hpV, 2 * 1 * q + C, hqV, by ring⟩
      · exact hpqU ⟨2 * (-1) * q + C, hqV, 2 * (-1) * p + C, hpV, by ring⟩
    · refine ⟨q, p, Or.inr ⟨rfl, rfl⟩, ε, hε, C, ?_, hqT⟩
      intro x hx; rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hpV
      · exact hV x hx
  · rcases L_clique_extend_vertex hodd hv hW'A hW'3 hε hV hqA hqW
        (fun x hx => isLEdge_symm (hW'pq x hx).2) with hqV | hqT
    · refine ⟨p, q, Or.inl ⟨rfl, rfl⟩, ε, hε, C, ?_, hpT⟩
      intro x hx; rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hqV
      · exact hV x hx
    · exfalso
      obtain ⟨x0, hx0⟩ := Finset.card_pos.1 (by omega : 0 < #W')
      rcases hε with rfl | rfl
      · exact hpqU ⟨4 * 1 * x0 + C - 2 * 1 * q, hqT x0 hx0, 4 * 1 * x0 + C - 2 * 1 * p, hpT x0 hx0, by ring⟩
      · exact hpqU ⟨4 * (-1) * x0 + C - 2 * (-1) * p, hpT x0 hx0, 4 * (-1) * x0 + C - 2 * (-1) * q, hqT x0 hx0, by ring⟩

/-- Kill the tight `U`-Gap boundary case `A = S ⊔ T` for `ε = -1` (`3 ≤ #W'`). -/
private lemma kill_outlier_tight_neg {N : ℕ} (hodd : N % 2 = 1) {A W' : Finset (ZMod N)}
    (hv : IsValidMod A) (hW'A : W' ⊆ A) (hW'3 : 3 ≤ #W')
    {p q C : ZMod N} (hpA : p ∈ A) (hqA : q ∈ A) (hpq : p ≠ q) (hpW : p ∉ W') (hqW : q ∉ W')
    (hV : ∀ x ∈ insert q W', 2 * (-1 : ZMod N) * x + C ∈ A)
    (hT : ∀ x ∈ W', 4 * (-1 : ZMod N) * x + C - 2 * (-1 : ZMod N) * p ∈ A)
    (htight : #A ≤ 2 * #W' + 1) : False := by
  classical
  let s : ZMod N → ZMod N := fun x => C - 2 * x
  let t : ZMod N → ZMod N := fun x => C + 2 * p - 4 * x
  let S := (insert q W').image s
  let T := W'.image t
  have hs_eq : ∀ x, 2 * (-1 : ZMod N) * x + C = s x := fun x => by dsimp [s]; ring
  have ht_eq : ∀ x, 4 * (-1 : ZMod N) * x + C - 2 * (-1 : ZMod N) * p = t x := fun x => by dsimp [t]; ring
  have hsA : ∀ x ∈ insert q W', s x ∈ A := fun x hx => (hs_eq x) ▸ hV x hx
  have htA : ∀ x ∈ W', t x ∈ A := fun x hx => (ht_eq x) ▸ hT x hx
  have hs_inj : Function.Injective s := fun a b h =>
    mul_two_cancel hodd (by dsimp [s] at h; linear_combination -h)
  have ht_inj : Function.Injective t := fun a b h =>
    mul_two_cancel hodd (mul_two_cancel hodd (by dsimp [t] at h; linear_combination -h))
  have hdj : Disjoint S T := by
    have h := outlier_disjoint_S_T (C := C) hodd hv (Finset.insert_subset hqA hW'A) hW'A hpA
      (fun h' => by rcases Finset.mem_insert.1 h' with rfl | h'; exact hpq rfl; exact hpW h') (Or.inr rfl)
    have eS : (insert q W').image (fun x => 2 * (-1 : ZMod N) * x + C) = S :=
      Finset.image_congr fun x _ => hs_eq x
    have eT : W'.image (fun y => 4 * (-1 : ZMod N) * y + C - 2 * (-1 : ZMod N) * p) = T :=
      Finset.image_congr fun x _ => ht_eq x
    rw [eS, eT] at h; exact h
  have hSc : #S = #W' + 1 := by rw [Finset.card_image_of_injective _ hs_inj, Finset.card_insert_of_notMem hqW]
  have hTc : #T = #W' := Finset.card_image_of_injective _ ht_inj
  have hSTsub : S ∪ T ⊆ A := Finset.union_subset
    (fun g hg => by rcases Finset.mem_image.1 hg with ⟨x, hx, rfl⟩; exact hsA x hx)
    (fun g hg => by rcases Finset.mem_image.1 hg with ⟨x, hx, rfl⟩; exact htA x hx)
  have hSTeq : S ∪ T = A := Finset.eq_of_subset_of_card_le hSTsub
    (by rw [Finset.card_union_of_disjoint hdj, hSc, hTc]; omega)
  -- Step 1: W' ∩ S = ∅, hence W' = T!
  have hW'_sub_T : W' ⊆ T := by
    intro x hxW'
    have hxST : x ∈ S ∪ T := hSTeq.symm ▸ hW'A hxW'
    rcases Finset.mem_union.1 hxST with hxS | hxT
    · exfalso
      rcases Finset.mem_image.1 hxS with ⟨y, hy, hsy⟩
      by_cases hxy : x = y
      · subst hxy
        have h3ap : x + t x = 2 * p := by dsimp [s, t] at hsy ⊢; linear_combination hsy
        have h := no_3ap_of_valid_odd hodd hv (hW'A hxW') (htA x hxW') hpA h3ap
        exact hpW (h.1 ▸ hxW')
      · have h3ap : x + s x = 2 * y := by dsimp [s] at hsy ⊢; linear_combination hsy
        have hyA : y ∈ A := (Finset.insert_subset hqA hW'A) hy
        have h := no_3ap_of_valid_odd hodd hv (hW'A hxW') (hsA x (Finset.mem_insert_of_mem hxW')) hyA h3ap
        exact hxy h.1
    · exact hxT
  have hW'eqT : W' = T := Finset.eq_of_subset_of_card_le hW'_sub_T (by rw [hTc])
  -- Step 2: Every x ∈ W' satisfies t x = x!
  have ht_fix : ∀ x ∈ W', t x = x := by
    intro x hxW'
    have hxT : x ∈ T := hW'eqT ▸ hxW'
    rcases Finset.mem_image.1 hxT with ⟨y, hyW', hty⟩
    by_cases hxy : x = y
    · subst hxy; exact hty
    · exfalso
      -- 2 * y + s x = x + s y + t x (no_two_plus_one_eq_three)!
      have heq : 2 * y + s x = x + s y + t x := by dsimp [s, t] at hty ⊢; linear_combination -hty
      have hx_ne_sy : x ≠ s y := fun h =>
        Finset.disjoint_left.1 hdj (Finset.mem_image_of_mem s (Finset.mem_insert_of_mem hyW'))
          (h ▸ (hW'eqT ▸ hxW'))
      have hsy_ne_tx : s y ≠ t x := fun h =>
        Finset.disjoint_left.1 hdj (Finset.mem_image_of_mem s (Finset.mem_insert_of_mem hyW'))
          (h ▸ Finset.mem_image_of_mem t hxW')
      have hx_ne_tx : x ≠ t x := fun h => hxy (ht_inj (hty.trans h)).symm
      exact no_two_plus_one_eq_three hv (hW'A hyW') (hsA x (Finset.mem_insert_of_mem hxW'))
        (hW'A hxW') (hsA y (Finset.mem_insert_of_mem hyW')) (htA x hxW')
        hx_ne_sy hx_ne_tx hsy_ne_tx heq
  -- Step 3: q ∈ S ⇒ q = s q; p ∈ S ⇒ p = s x1 for some x1 ∈ W'!
  have hqS : q ∈ S := by
    have hqST : q ∈ S ∪ T := hSTeq.symm ▸ hqA
    exact (Finset.mem_union.1 hqST).resolve_right (by rw [← hW'eqT]; exact hqW)
  have hq_sq : q = s q := by
    rcases Finset.mem_image.1 hqS with ⟨y, hy, hsy⟩
    rcases Finset.mem_insert.1 hy with rfl | hyW'
    · exact hsy.symm
    · exfalso
      -- q = s y => s q + t y = 2 * p (3-AP!)
      have h3ap : s q + t y = 2 * p := by dsimp [s, t] at hsy ⊢; linear_combination 2 * hsy
      have h := no_3ap_of_valid_odd hodd hv (hsA q (Finset.mem_insert_self q W')) (htA y hyW') hpA h3ap
      have hty_fix := ht_fix y hyW'
      rw [hty_fix] at h
      exact hpW (h.2 ▸ hyW')
  have hpS : p ∈ S := by
    have hpST : p ∈ S ∪ T := hSTeq.symm ▸ hpA
    exact (Finset.mem_union.1 hpST).resolve_right (by rw [← hW'eqT]; exact hpW)
  rcases Finset.mem_image.1 hpS with ⟨x1, hx1_ins, hsx1⟩
  have hx1W' : x1 ∈ W' := by
    rcases Finset.mem_insert.1 hx1_ins with rfl | hx1W'
    · exact absurd (hq_sq.trans hsx1) hpq.symm
    · exact hx1W'
  -- Step 4: Pick two other distinct x2, x3 ∈ W'.erase x1 => 2*s x2 + 2*s x3 = x1 + x2 + x3 + p!
  obtain ⟨x2, hx2', x3, hx3', h23⟩ := Finset.one_lt_card.1 (by
    rw [Finset.card_erase_of_mem hx1W']; omega : 1 < #(W'.erase x1))
  have hx2W' : x2 ∈ W' := (Finset.mem_erase.1 hx2').2
  have hx3W' : x3 ∈ W' := (Finset.mem_erase.1 hx3').2
  have h12 : x1 ≠ x2 := (Finset.mem_erase.1 hx2').1.symm
  have h13 : x1 ≠ x3 := (Finset.mem_erase.1 hx3').1.symm
  have h1p : x1 ≠ p := fun h => hpW (h ▸ hx1W')
  have h2p : x2 ≠ p := fun h => hpW (h ▸ hx2W')
  have h3p : x3 ≠ p := fun h => hpW (h ▸ hx3W')
  have hf1 := ht_fix x1 hx1W'
  have hf2 := ht_fix x2 hx2W'
  have hf3 := ht_fix x3 hx3W'
  have heq4 : 2 * s x2 + 2 * s x3 = x1 + x2 + x3 + p := by
    dsimp [s, t] at hf1 hf2 hf3 hsx1 ⊢
    linear_combination -hf1 + hf2 + hf3 + 3 * hsx1
  let P : Multiset (ZMod N) := {s x2, s x2, s x3, s x3}
  let Q : Finset (ZMod N) := {x1, x2, x3, p}
  have hPA : ∀ z ∈ P, z ∈ A := by
    intro z hz; simp [P] at hz
    rcases hz with rfl | rfl
    · exact hsA x2 (Finset.mem_insert_of_mem hx2W')
    · exact hsA x3 (Finset.mem_insert_of_mem hx3W')
  have hQA : Q ⊆ A := by
    intro z hz; simp [Q] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact hW'A hx1W'
    · exact hW'A hx2W'
    · exact hW'A hx3W'
    · exact hpA
  have hQcard : #Q = 4 := by
    simp [Q, Finset.card_insert_of_notMem, h12, h13, h1p, h23, h2p, h3p]
  have hQsum : ∑ z ∈ Q, z = x1 + x2 + x3 + p := by
    simp [Q, Finset.sum_insert, h12, h13, h1p, h23, h2p, h3p]; ring
  have hmeq := multiset_eq_of_valid hv P hPA Q hQA (by rw [hQcard]; simp [P])
    (by rw [hQsum]; simp [P]; linear_combination heq4)
  have hcnt : P.count (s x2) = Q.val.count (s x2) := by rw [hmeq]
  have h1 : 2 ≤ P.count (s x2) := by simp [P]
  have h2 : Q.val.count (s x2) ≤ 1 := Multiset.nodup_iff_count_le_one.1 Q.nodup (s x2)
  omega

/-- Path decomposition helper for an injective map `t` on finite `W'` with no cycles inside `W'`
and at most one element `x0 ∈ W'` outside `t(W')`. -/
private lemma finset_path_of_no_cycle {α : Type*} [DecidableEq α]
    {W' : Finset α} {t : α → α} (ht_inj : Function.Injective t)
    {x0 : α} (hx0 : x0 ∈ W')
    (hcov : ∀ x ∈ W', x ≠ x0 → ∃ y ∈ W', t y = x)
    (hno_cyc : ∀ C : Finset α, C ⊆ W' → C.Nonempty → (∀ x ∈ C, t x ∈ C) → False) :
    (∀ k < #W', t^[k] x0 ∈ W') ∧
    t^[#W'] x0 ∉ W' ∧
    Set.InjOn (fun k => t^[k] x0) (Finset.range #W' : Set ℕ) ∧
    (Finset.range #W').image (fun k => t^[k] x0) = W' := by
  classical
  -- Helper: any collision t^[i] x0 = t^[j] x0 (i < j) with all iterates < j in W' gives a cycle!
  have kill_collision : ∀ i j : ℕ, i < j → (∀ k < j, t^[k] x0 ∈ W') → t^[i] x0 = t^[j] x0 → False := by
    intro i j hlt hkin hij_eq
    let C := (Finset.Ico i j).image (fun k => t^[k] x0)
    apply hno_cyc C
    · intro y hy; rcases Finset.mem_image.1 hy with ⟨k, hk, rfl⟩
      exact hkin k (Finset.mem_Ico.1 hk).2
    · exact ⟨t^[i] x0, Finset.mem_image.2 ⟨i, Finset.mem_Ico.2 ⟨le_refl i, hlt⟩, rfl⟩⟩
    · intro y hy; rcases Finset.mem_image.1 hy with ⟨k, hk, rfl⟩
      rcases Finset.mem_Ico.1 hk with ⟨hik, hkj⟩
      by_cases hk1 : k + 1 = j
      · refine Finset.mem_image.2 ⟨i, Finset.mem_Ico.2 ⟨le_refl i, hlt⟩, ?_⟩
        rw [hij_eq, ← hk1, Function.iterate_succ_apply']
      · refine Finset.mem_image.2 ⟨k + 1, Finset.mem_Ico.2 ⟨by omega, by omega⟩, ?_⟩
        rw [Function.iterate_succ_apply']
  -- Step 1: ∃ k ≤ #W', t^[k] x0 ∉ W' (otherwise by pigeonhole on #W'+1 values, we get a cycle!)
  have hex_out : ∃ k : ℕ, t^[k] x0 ∉ W' := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.range (#W' + 1)).image (fun k => t^[k] x0) ⊆ W' := by
      intro y hy; rcases Finset.mem_image.1 hy with ⟨k, _, rfl⟩; exact hall k
    have hnotinj : ¬ Set.InjOn (fun k => t^[k] x0) (Finset.range (#W' + 1) : Set ℕ) := by
      intro hinj
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hcard; omega
    rw [Set.InjOn] at hnotinj
    push Not at hnotinj
    rcases hnotinj with ⟨i, _, j, _, hij_eq, hij_ne⟩
    rcases lt_or_gt_of_ne hij_ne with hlt | hlt
    · exact kill_collision i j hlt (fun k _ => hall k) hij_eq
    · exact kill_collision j i hlt (fun k _ => hall k) hij_eq.symm
  let m := Nat.find hex_out
  have hm_out : t^[m] x0 ∉ W' := Nat.find_spec hex_out
  have hm_in : ∀ k < m, t^[k] x0 ∈ W' := fun k hk => by
    by_contra h; exact Nat.find_min hex_out hk h
  have hm_pos : 0 < m := by
    by_contra h0; have : m = 0 := by omega
    rw [this] at hm_out; exact hm_out hx0
  -- Step 2: k ↦ t^[k] x0 is injective on range m (otherwise cycle!)
  have hm_inj : Set.InjOn (fun k => t^[k] x0) (Finset.range m : Set ℕ) := by
    intro i hi j hj hij_eq
    by_contra hij_ne
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    rcases lt_or_gt_of_ne hij_ne with hlt | hlt
    · exact kill_collision i j hlt (fun k hk => hm_in k (by omega)) hij_eq
    · exact kill_collision j i hlt (fun k hk => hm_in k (by omega)) hij_eq.symm
  -- Step 3: P := (range m).image (t^[·] x0) equals W' (otherwise W' \ P is nonempty and t-closed!)
  let P := (Finset.range m).image (fun k => t^[k] x0)
  have hPsub : P ⊆ W' := fun y hy => by
    rcases Finset.mem_image.1 hy with ⟨k, hk, rfl⟩; exact hm_in k (Finset.mem_range.1 hk)
  have hPeq : P = W' := by
    by_contra hne
    let R := W' \ P
    have hRne : R.Nonempty := Finset.sdiff_nonempty.2 (fun h => hne (Finset.Subset.antisymm hPsub h))
    -- Every x ∈ R has a preimage y ∈ R (so R ⊆ R.image t, hence R.image t = R, so t maps R into R!)
    have hRsub_img : R ⊆ R.image t := by
      intro x hxR
      rcases Finset.mem_sdiff.1 hxR with ⟨hxW', hxP⟩
      have hxx0 : x ≠ x0 := fun h => hxP (h ▸ Finset.mem_image.2 ⟨0, Finset.mem_range.2 hm_pos, rfl⟩)
      rcases hcov x hxW' hxx0 with ⟨y, hyW', hty⟩
      have hyP : y ∉ P := by
        intro hyP
        rcases Finset.mem_image.1 hyP with ⟨k, hk, rfl⟩
        have hkm : k < m := Finset.mem_range.1 hk
        by_cases hk1 : k + 1 = m
        · apply hm_out
          rw [← hk1, Function.iterate_succ_apply', hty]; exact hxW'
        · apply hxP
          refine Finset.mem_image.2 ⟨k + 1, Finset.mem_range.2 (by omega), ?_⟩
          rw [Function.iterate_succ_apply', hty]
      exact Finset.mem_image.2 ⟨y, Finset.mem_sdiff.2 ⟨hyW', hyP⟩, hty⟩
    have hRimg_eq : R.image t = R :=
      (Finset.eq_of_subset_of_card_le hRsub_img (by rw [Finset.card_image_of_injective R ht_inj])).symm
    exact hno_cyc R (Finset.sdiff_subset) hRne (fun x hx => hRimg_eq ▸ Finset.mem_image_of_mem t hx)
  have hmeq : m = #W' := by
    rw [← hPeq, Finset.card_image_of_injOn hm_inj, Finset.card_range]
  rw [← hmeq]
  exact ⟨hm_in, hm_out, hm_inj, hPeq⟩

/-- Kill the tight `U`-Gap boundary case `A = S ⊔ T` for `ε = +1` (`3 ≤ #W'`). -/
private lemma kill_outlier_tight_pos {N : ℕ} (hodd : N % 2 = 1) {A W' : Finset (ZMod N)}
    (hv : IsValidMod A) (hW'A : W' ⊆ A) (hW'3 : 3 ≤ #W')
    {p q C : ZMod N} (hpA : p ∈ A) (hqA : q ∈ A) (hpq : p ≠ q) (hpW : p ∉ W') (hqW : q ∉ W')
    (hV : ∀ x ∈ insert q W', 2 * (1 : ZMod N) * x + C ∈ A)
    (hT : ∀ x ∈ W', 4 * (1 : ZMod N) * x + C - 2 * (1 : ZMod N) * p ∈ A)
    (htight : #A ≤ 2 * #W' + 1) : False := by
  classical
  let s : ZMod N → ZMod N := fun x => 2 * x + C
  let t : ZMod N → ZMod N := fun x => 4 * x + C - 2 * p
  let S := (insert q W').image s
  let T := W'.image t
  have hs_eq : ∀ x, 2 * (1 : ZMod N) * x + C = s x := fun x => by dsimp [s]; ring
  have ht_eq : ∀ x, 4 * (1 : ZMod N) * x + C - 2 * (1 : ZMod N) * p = t x := fun x => by dsimp [t]; ring
  have hsA : ∀ x ∈ insert q W', s x ∈ A := fun x hx => (hs_eq x) ▸ hV x hx
  have htA : ∀ x ∈ W', t x ∈ A := fun x hx => (ht_eq x) ▸ hT x hx
  have hs_inj : Function.Injective s := fun a b h =>
    mul_two_cancel hodd (by dsimp [s] at h; linear_combination h)
  have ht_inj : Function.Injective t := fun a b h =>
    mul_two_cancel hodd (mul_two_cancel hodd (by dsimp [t] at h; linear_combination h))
  have hdj : Disjoint S T := by
    have h := outlier_disjoint_S_T (C := C) hodd hv (Finset.insert_subset hqA hW'A) hW'A hpA
      (fun h' => by rcases Finset.mem_insert.1 h' with rfl | h'; exact hpq rfl; exact hpW h') (Or.inl rfl)
    have eS : (insert q W').image (fun x => 2 * (1 : ZMod N) * x + C) = S :=
      Finset.image_congr fun x _ => hs_eq x
    have eT : W'.image (fun y => 4 * (1 : ZMod N) * y + C - 2 * (1 : ZMod N) * p) = T :=
      Finset.image_congr fun x _ => ht_eq x
    rw [eS, eT] at h; exact h
  have hSc : #S = #W' + 1 := by rw [Finset.card_image_of_injective _ hs_inj, Finset.card_insert_of_notMem hqW]
  have hTc : #T = #W' := Finset.card_image_of_injective _ ht_inj
  have hSTsub : S ∪ T ⊆ A := Finset.union_subset
    (fun g hg => by rcases Finset.mem_image.1 hg with ⟨x, hx, rfl⟩; exact hsA x hx)
    (fun g hg => by rcases Finset.mem_image.1 hg with ⟨x, hx, rfl⟩; exact htA x hx)
  have hSTeq : S ∪ T = A := Finset.eq_of_subset_of_card_le hSTsub
    (by rw [Finset.card_union_of_disjoint hdj, hSc, hTc]; omega)
  -- Step 1: No x ∈ W' equals s y for any y ∈ W'!
  have hW'_no_sW : ∀ x ∈ W', ∀ y ∈ W', x ≠ s y := by
    intro x hxW' y hyW' hxy
    by_cases heq : x = y
    · subst heq
      obtain ⟨z, hzW', hzx⟩ := Finset.exists_mem_ne (by omega : 1 < #W') x
      have h3ap : x + s z = 2 * z := by dsimp [s] at hxy ⊢; linear_combination -hxy
      have h := no_3ap_of_valid_odd hodd hv (hW'A hxW') (hsA z (Finset.mem_insert_of_mem hzW')) (hW'A hzW') h3ap
      exact hzx h.1.symm
    · -- 2 * z + t x = s x + s z + t y for a third z ∈ W' \ {x, y}!
      have hc1 : 1 ≤ #((W'.erase x).erase y) := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm heq, hyW'⟩),
          Finset.card_erase_of_mem hxW']; omega
      obtain ⟨z, hz'⟩ := Finset.card_pos.1 (by omega : 0 < #((W'.erase x).erase y))
      have hzy : z ≠ y := (Finset.mem_erase.1 hz').1
      have hzx : z ≠ x := (Finset.mem_erase.1 (Finset.mem_erase.1 hz').2).1
      have hzW' : z ∈ W' := (Finset.mem_erase.1 (Finset.mem_erase.1 hz').2).2
      have h21 : 2 * z + t x = s x + s z + t y := by
        dsimp [s, t] at hxy ⊢; linear_combination 2 * hxy
      have hsxz : s x ≠ s z := fun h => hzx (hs_inj h).symm
      have hsxty : s x ≠ t y := fun h =>
        Finset.disjoint_left.1 hdj (Finset.mem_image_of_mem s (Finset.mem_insert_of_mem hxW'))
          (h ▸ Finset.mem_image_of_mem t hyW')
      have hszty : s z ≠ t y := fun h =>
        Finset.disjoint_left.1 hdj (Finset.mem_image_of_mem s (Finset.mem_insert_of_mem hzW'))
          (h ▸ Finset.mem_image_of_mem t hyW')
      exact no_two_plus_one_eq_three hv (hW'A hzW') (htA x hxW')
        (hsA x (Finset.mem_insert_of_mem hxW')) (hsA z (Finset.mem_insert_of_mem hzW'))
        (htA y hyW') hsxz hsxty hszty h21
  -- Step 2: Every x ∈ W' satisfies x = s q ∨ x ∈ T!
  have hW'_in : ∀ x ∈ W', x = s q ∨ x ∈ T := by
    intro x hxW'
    have hxST : x ∈ S ∪ T := hSTeq.symm ▸ hW'A hxW'
    rcases Finset.mem_union.1 hxST with hxS | hxT
    · rcases Finset.mem_image.1 hxS with ⟨y, hy, hsy⟩
      rcases Finset.mem_insert.1 hy with rfl | hyW'
      · exact Or.inl hsy.symm
      · exact absurd hsy.symm (hW'_no_sW x hxW' y hyW')
    · exact Or.inr hxT
  -- Step 3: t has NO nonempty cycle C ⊆ W' (since (2*#C)*p = ∑ C + ∑ s(C) violates multiset_eq_of_valid!)
  have hno_cyc : ∀ K : Finset (ZMod N), K ⊆ W' → K.Nonempty → (∀ x ∈ K, t x ∈ K) → False := by
    intro K hKW' hKne hKt
    have hKimg : K.image t = K :=
      Finset.eq_of_subset_of_card_le
        (fun y hy => by rcases Finset.mem_image.1 hy with ⟨x, hx, rfl⟩; exact hKt x hx)
        (by rw [Finset.card_image_of_injective K ht_inj])
    -- Notice K ⊆ T (since K = K.image t ⊆ W'.image t = T), so K is disjoint from K.image s ⊆ S!
    have hK_sub_T : K ⊆ T := by
      rw [← hKimg]; exact Finset.image_subset_image hKW'
    have hKs_sub_S : K.image s ⊆ S :=
      Finset.image_subset_image (hKW'.trans (Finset.subset_insert q W'))
    have hdjK : Disjoint K (K.image s) := hdj.symm.mono hK_sub_T hKs_sub_S
    have hsum_t : ∑ x ∈ K, t x = ∑ x ∈ K, x := by
      conv_rhs => rw [← hKimg]
      rw [Finset.sum_image (fun _ _ _ _ h => ht_inj h)]
    have hsum_eq : ((2 * #K : ℕ) : ZMod N) * p = ∑ x ∈ K ∪ K.image s, x := by
      rw [Finset.sum_union hdjK, Finset.sum_image (fun _ _ _ _ h => hs_inj h)]
      have h1 : ∑ x ∈ K, (4 * x + C - 2 * p) = ∑ x ∈ K, x := hsum_t
      have h2 : ∑ x ∈ K, (4 * x + C - 2 * p) =
          4 * (∑ x ∈ K, x) + (#K : ZMod N) * C - (2 * (#K : ZMod N)) * p := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
        ring
      have h3 : ∑ x ∈ K, s x = 2 * (∑ x ∈ K, x) + (#K : ZMod N) * C := by
        dsimp [s]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      rw [h3]
      push_cast
      linear_combination h2 - h1
    let P := Multiset.replicate (2 * #K) p
    let Q := K ∪ K.image s
    have hPA : ∀ z ∈ P, z ∈ A := fun z hz => by
      rw [Multiset.mem_replicate] at hz; exact hz.2 ▸ hpA
    have hQA : Q ⊆ A := Finset.union_subset (hKW'.trans hW'A)
      (fun g hg => by rcases Finset.mem_image.1 hg with ⟨x, hx, rfl⟩; exact hsA x (Finset.mem_insert_of_mem (hKW' hx)))
    have hQcard : #Q = 2 * #K := by
      rw [Finset.card_union_of_disjoint hdjK, Finset.card_image_of_injective K hs_inj]; omega
    have hmeq := multiset_eq_of_valid hv P hPA Q hQA
      (by rw [Multiset.card_replicate, hQcard])
      (by rw [Multiset.sum_replicate, nsmul_eq_mul, hsum_eq])
    have hcnt : P.count p = Q.val.count p := by rw [hmeq]
    have h1 : 2 ≤ P.count p := by
      rw [Multiset.count_replicate_self]
      have : 1 ≤ #K := Finset.card_pos.2 hKne; omega
    have h2 : Q.val.count p ≤ 1 := Multiset.nodup_iff_count_le_one.1 Q.nodup p
    omega
  -- Step 4: Therefore s q ∈ W' (else W' ⊆ T ⇒ W' = T ⇒ t maps W' into W', cycle!)
  have hsqW' : s q ∈ W' := by
    by_contra hnot
    have hsub : W' ⊆ T := fun x hx => (hW'_in x hx).resolve_left (fun h => hnot (h ▸ hx))
    have heq : W' = T := Finset.eq_of_subset_of_card_le hsub (by rw [hTc])
    exact hno_cyc W' (Finset.Subset.refl W') (Finset.card_pos.1 (by omega))
      (fun x hx => heq.symm ▸ Finset.mem_image_of_mem t hx)
  -- Step 5: Apply finset_path_of_no_cycle starting from x0 = s q!
  obtain ⟨hg_in, hg_out, hg_inj, hg_eq⟩ := finset_path_of_no_cycle ht_inj hsqW'
    (fun x hx hne => by
      have hxT : x ∈ T := (hW'_in x hx).resolve_left hne
      exact Finset.mem_image.1 hxT) hno_cyc
  set m := #W'
  let g : ℕ → ZMod N := fun k => t^[k] (s q)
  have hg_step : ∀ k, g (k + 1) = 4 * g k + C - 2 * p := fun k => by
    dsimp only [g]; rw [Function.iterate_succ_apply']
  -- Step 6: p = t (g (m - 1)) = g m!
  have hp_not_S : p ∉ S := by
    intro hpS
    rcases Finset.mem_image.1 hpS with ⟨y, hy, hsy⟩
    rcases Finset.mem_insert.1 hy with rfl | hyW'
    · exact hpW (hsy ▸ hsqW')
    · have h3ap : p + t y = 2 * y := by dsimp [s, t] at hsy ⊢; linear_combination hsy
      have h := no_3ap_of_valid_odd hodd hv hpA (htA y hyW') (hW'A hyW') h3ap
      exact hpW (h.1 ▸ hyW')
  have hpT : p ∈ T := (Finset.mem_union.1 (hSTeq.symm ▸ hpA)).resolve_left hp_not_S
  have hp_eq_gm : p = g m := by
    rcases Finset.mem_image.1 hpT with ⟨y, hyW', hty⟩
    rw [← hg_eq] at hyW'
    rcases Finset.mem_image.1 hyW' with ⟨k, hk, rfl⟩
    have hkm : k < m := Finset.mem_range.1 hk
    by_cases hkm1 : k + 1 = m
    · rw [← hty, ← hkm1]; dsimp only [g]; rw [Function.iterate_succ_apply']
    · exfalso; apply hpW
      rw [← hty]; have := hg_in (k + 1) (by omega)
      rwa [Function.iterate_succ_apply'] at this
  -- Step 7: q ∈ S and q ≠ s q ⇒ q = s (g r) for some r < m!
  have hq_not_T : q ∉ T := by
    intro hqT
    rcases Finset.mem_image.1 hqT with ⟨y, hyW', hty⟩
    rw [← hg_eq] at hyW'
    rcases Finset.mem_image.1 hyW' with ⟨k, hk, rfl⟩
    have hkm : k < m := Finset.mem_range.1 hk
    by_cases hkm1 : k + 1 = m
    · apply hpq; rw [hp_eq_gm, ← hkm1]; dsimp only [g]; rw [Function.iterate_succ_apply']; exact hty
    · apply hqW; rw [← hty]; have := hg_in (k + 1) (by omega)
      rwa [Function.iterate_succ_apply'] at this
  have hqS : q ∈ S := (Finset.mem_union.1 (hSTeq.symm ▸ hqA)).resolve_right hq_not_T
  rcases Finset.mem_image.1 hqS with ⟨yq, hyq, hsq_eq⟩
  have hyqW' : yq ∈ W' := by
    rcases Finset.mem_insert.1 hyq with hyq_eq | hyqW'
    · exfalso
      subst yq
      obtain ⟨x, hxW'⟩ := Finset.card_pos.1 (by omega : 0 < #W')
      have h3ap : q + s x = 2 * x := by dsimp [s] at hsq_eq ⊢; linear_combination hsq_eq
      have h := no_3ap_of_valid_odd hodd hv hqA (hsA x (Finset.mem_insert_of_mem hxW')) (hW'A hxW') h3ap
      exact hqW (h.1 ▸ hxW')
    · exact hyqW'
  rw [← hg_eq] at hyqW'
  rcases Finset.mem_image.1 hyqW' with ⟨r, hr_rng, rfl⟩
  have hr_lt : r < m := Finset.mem_range.1 hr_rng
  -- Helper sum formula: for any K < m,
  --   ∑ i ∈ range K, g (i + 1) = 2 * (∑ i ∈ range K, g i) + ∑ i ∈ range K, s (g i) - 2 * K * p
  have hsum_step : ∀ K : ℕ,
      ∑ i ∈ Finset.range K, g (i + 1) =
        2 * (∑ i ∈ Finset.range K, g i) + (∑ i ∈ Finset.range K, s (g i)) - (2 * (K : ZMod N)) * p := by
    intro K
    have h1 : ∀ i ∈ Finset.range K, g (i + 1) = 2 * g i + s (g i) - 2 * p := fun i _ => by
      rw [hg_step]; dsimp [s]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have hshift : ∀ K : ℕ, (∑ i ∈ Finset.range K, g (i + 1)) + g 0 = (∑ i ∈ Finset.range K, g i) + g K := by
    intro K; induction K with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ]; linear_combination ih
  -- Step 8: Split on r = 0, 1 ≤ r ≤ m - 2, r = m - 1!
  by_cases hr0 : r = 0
  · -- Case r = 0: q = s (g 0), g 0 = s q => 3 * s (g 1) = g 0 + g 1 + g 2!
    subst hr0
    have hg0_eq : g 0 = 2 * q + C := rfl
    have hq_eq' : q = 2 * g 0 + C := hsq_eq.symm
    have hg1_eq : g 1 = 4 * g 0 + C - 2 * p := hg_step 0
    have hg2_eq : g 2 = 4 * g 1 + C - 2 * p := hg_step 1
    have h21 : 2 * s (g 1) + s (g 1) = g 0 + g 1 + g 2 := by
      dsimp [s] at *; linear_combination -hg2_eq + hg1_eq - hg0_eq - 2 * hq_eq'
    have h01 : g 0 ≠ g 1 := fun h => by
      have := hg_inj (Finset.mem_range.2 (by omega)) (Finset.mem_range.2 (by omega)) h; omega
    have h02 : g 0 ≠ g 2 := fun h => by
      have := hg_inj (Finset.mem_range.2 (by omega)) (Finset.mem_range.2 (by omega)) h; omega
    have h12 : g 1 ≠ g 2 := fun h => by
      have := hg_inj (Finset.mem_range.2 (by omega)) (Finset.mem_range.2 (by omega)) h; omega
    exact no_two_plus_one_eq_three hv (hsA (g 1) (Finset.mem_insert_of_mem (hg_in 1 (by omega))))
      (hsA (g 1) (Finset.mem_insert_of_mem (hg_in 1 (by omega))))
      (hW'A (hg_in 0 (by omega))) (hW'A (hg_in 1 (by omega))) (hW'A (hg_in 2 (by omega)))
      h01 h02 h12 h21
  by_cases hrm1 : r = m - 1
  · -- Case r = m - 1: 3 * g (m - 1) + 4 * g (m - 2) + (2*m - 6) * p = ∑ a ∈ A, a!
    have hg0W' : g 0 ∈ W' := hsqW'
    have hsumA : ∑ a ∈ A, a = (∑ i ∈ Finset.range m, g i) + (∑ i ∈ Finset.range m, s (g i)) + p := by
      -- A = S ⊔ T; S = insert (s q) (W'.image s) = insert (g 0) ((range m).image (s ∘ g));
      -- T = (W'.erase (g 0)) ∪ {p} = (range m \ {0}).image g ∪ {p}!
      have hT_eq : T = insert p (W'.erase (g 0)) := by
        symm; apply Finset.eq_of_subset_of_card_le
        · refine Finset.insert_subset hpT (fun x hx => ?_)
          exact (hW'_in x (Finset.mem_of_mem_erase hx)).resolve_left (Finset.mem_erase.1 hx).1
        · rw [Finset.card_insert_of_notMem (fun h => hpW (Finset.mem_of_mem_erase h)),
            Finset.card_erase_of_mem hg0W', hTc]; omega
      have hS_eq : S = insert (g 0) (W'.image s) := Finset.image_insert s q W'
      have hg0_not_sW : g 0 ∉ W'.image s := by
        intro h; rcases Finset.mem_image.1 h with ⟨y, hyW', hy⟩
        exact hW'_no_sW (g 0) hg0W' y hyW' hy.symm
      rw [← hSTeq, Finset.sum_union hdj, hS_eq, hT_eq,
        Finset.sum_insert hg0_not_sW,
        Finset.sum_insert (fun h => hpW (Finset.mem_of_mem_erase h))]
      have hW'sum : g 0 + ∑ x ∈ W'.erase (g 0), x = ∑ x ∈ W', x :=
        Finset.add_sum_erase W' (fun x => x) hg0W'
      have hW'g : ∑ x ∈ W', x = ∑ i ∈ Finset.range m, g i := by
        rw [← hg_eq, Finset.sum_image (fun i hi j hj h => hg_inj hi hj h)]
      have hW'sg : ∑ x ∈ W'.image s, x = ∑ i ∈ Finset.range m, s (g i) := by
        rw [Finset.sum_image (fun _ _ _ _ h => hs_inj h), ← hg_eq,
          Finset.sum_image (fun i hi j hj h => hg_inj hi hj h)]
      linear_combination hW'sum + hW'g + hW'sg
    have hK := hsum_step (m - 2)
    have hsh := hshift (m - 2)
    -- Split ∑ range m = (∑ range (m - 2)) + g (m - 2) + g (m - 1)
    have hsplit_g : ∑ i ∈ Finset.range m, g i =
        (∑ i ∈ Finset.range (m - 2), g i) + g (m - 2) + g (m - 1) := by
      have hm2 : m = (m - 2) + 1 + 1 := by omega
      conv_lhs => rw [hm2, Finset.sum_range_succ, Finset.sum_range_succ]
      have h1 : m - 2 + 1 = m - 1 := by omega
      rw [h1]
    have hsplit_sg : ∑ i ∈ Finset.range m, s (g i) =
        (∑ i ∈ Finset.range (m - 2), s (g i)) + s (g (m - 2)) + s (g (m - 1)) := by
      have hm2 : m = (m - 2) + 1 + 1 := by omega
      conv_lhs => rw [hm2, Finset.sum_range_succ, Finset.sum_range_succ]
      have h1 : m - 2 + 1 = m - 1 := by omega
      rw [h1]
    have hg0_eq : g 0 = 2 * q + C := rfl
    have hq_eq' : q = 2 * g (m - 1) + C := by rw [← hrm1]; exact hsq_eq.symm
    have hp_step : p = 4 * g (m - 1) + C - 2 * p := by
      have hm1 : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hp_eq_gm, hm1]
      exact hg_step (m - 1)
    have hsum_final : 3 * g (m - 1) + 4 * g (m - 2) + ((2 * m - 6 : ℕ) : ZMod N) * p = ∑ a ∈ A, a := by
      have hcast1 : ((2 * m - 6 : ℕ) : ZMod N) = 2 * ((m - 2 : ℕ) : ZMod N) - 2 := by
        have h1 : 2 * m - 6 + 2 = 2 * (m - 2) := by omega
        have h2 := congrArg (Nat.cast (R := ZMod N)) h1
        push_cast at h2; linear_combination h2
      rw [hcast1, hsumA, hsplit_g, hsplit_sg]
      dsimp [s] at hK hq_eq' ⊢
      linear_combination hK - hsh + hg0_eq + 2 * hq_eq' - hp_step
    let P : Multiset (ZMod N) :=
      Multiset.replicate 3 (g (m - 1)) + Multiset.replicate 4 (g (m - 2)) + Multiset.replicate (2 * m - 6) p
    have hPA : ∀ z ∈ P, z ∈ A := by
      intro z hz
      simp only [P, Multiset.mem_add, Multiset.mem_replicate] at hz
      rcases hz with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩
      · exact hW'A (hg_in (m - 1) (by omega))
      · exact hW'A (hg_in (m - 2) (by omega))
      · exact hpA
    have hAcard : #A = 2 * m + 1 := by
      rw [← hSTeq, Finset.card_union_of_disjoint hdj, hSc, hTc]; omega
    have hmeq := multiset_eq_of_valid hv P hPA A (Finset.Subset.refl A)
      (by simp only [P, Multiset.card_add, Multiset.card_replicate]; omega)
      (by simp only [P, Multiset.sum_add, Multiset.sum_replicate, nsmul_eq_mul]; push_cast; exact hsum_final)
    have hcnt : P.count (g (m - 1)) = A.val.count (g (m - 1)) := by rw [hmeq]
    have h1 : 3 ≤ P.count (g (m - 1)) := by
      simp only [P, Multiset.count_add, Multiset.count_replicate_self]; omega
    have h2 : A.val.count (g (m - 1)) ≤ 1 := Multiset.nodup_iff_count_le_one.1 A.nodup _
    omega
  · -- Case 1 ≤ r ≤ m - 2: on Q = {g 0..g (r+1)} ∪ {s(g 0)..s(g (r+1))} ∪ {p} (#Q = 2*r + 5),
    -- 2 * g (r + 1) + 4 * g r + (2*r - 1) * p = ∑ a ∈ Q, a!
    have hr1 : 1 ≤ r := by omega
    have hr2 : r + 1 < m := by omega
    let Gset := (Finset.range (r + 2)).image g
    let Sset := (Finset.range (r + 2)).image (fun i => s (g i))
    have hGsubW' : Gset ⊆ W' := fun x hx => by
      rcases Finset.mem_image.1 hx with ⟨i, hi, rfl⟩
      exact hg_in i (by have := Finset.mem_range.1 hi; omega)
    have hSsubS : Sset ⊆ S := fun x hx => by
      rcases Finset.mem_image.1 hx with ⟨i, hi, rfl⟩
      exact Finset.mem_image_of_mem s (Finset.mem_insert_of_mem (hg_in i (by have := Finset.mem_range.1 hi; omega)))
    have hdjGS : Disjoint Gset Sset := by
      rw [Finset.disjoint_left]; intro x hxG hxS
      rcases Finset.mem_image.1 hxG with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.1 hxS with ⟨j, hj, hjeq⟩
      exact hW'_no_sW (g i) (hg_in i (by have := Finset.mem_range.1 hi; omega))
        (g j) (hg_in j (by have := Finset.mem_range.1 hj; omega)) hjeq.symm
    have hp_not_GS : p ∉ Gset ∪ Sset := by
      intro h; rcases Finset.mem_union.1 h with hG | hS
      · exact hpW (hGsubW' hG)
      · exact hp_not_S (hSsubS hS)
    let Q := insert p (Gset ∪ Sset)
    have hQA : Q ⊆ A := Finset.insert_subset hpA (Finset.union_subset (hGsubW'.trans hW'A)
      (fun x hx => by rcases Finset.mem_image.1 (hSsubS hx) with ⟨y, hy, rfl⟩; exact hsA y hy))
    have hGinj : Set.InjOn g (Finset.range (r + 2) : Set ℕ) :=
      hg_inj.mono (fun i hi => Finset.mem_range.2 (by have := Finset.mem_range.1 hi; omega))
    have hSinj : Set.InjOn (fun i => s (g i)) (Finset.range (r + 2) : Set ℕ) :=
      fun i hi j hj h => hGinj hi hj (hs_inj h)
    have hQcard : #Q = 2 * r + 5 := by
      rw [Finset.card_insert_of_notMem hp_not_GS, Finset.card_union_of_disjoint hdjGS,
        Finset.card_image_of_injOn hGinj, Finset.card_image_of_injOn hSinj, Finset.card_range]
      omega
    have hQsum : ∑ x ∈ Q, x = p + (∑ i ∈ Finset.range (r + 2), g i) + (∑ i ∈ Finset.range (r + 2), s (g i)) := by
      rw [Finset.sum_insert hp_not_GS, Finset.sum_union hdjGS,
        Finset.sum_image (fun i hi j hj h => hGinj hi hj h),
        Finset.sum_image (fun i hi j hj h => hSinj hi hj h)]
      ring
    have hK := hsum_step r
    have hsh := hshift r
    have hsplit_g : ∑ i ∈ Finset.range (r + 2), g i = (∑ i ∈ Finset.range r, g i) + g r + g (r + 1) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hsplit_sg : ∑ i ∈ Finset.range (r + 2), s (g i) =
        (∑ i ∈ Finset.range r, s (g i)) + s (g r) + s (g (r + 1)) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hg0_eq : g 0 = 2 * q + C := rfl
    have hq_eq' : q = 2 * g r + C := hsq_eq.symm
    have hgr1 : g (r + 1) = 4 * g r + C - 2 * p := hg_step r
    have hsum_final : 2 * g (r + 1) + 4 * g r + ((2 * r - 1 : ℕ) : ZMod N) * p = ∑ x ∈ Q, x := by
      have hcast : ((2 * r - 1 : ℕ) : ZMod N) = 2 * (r : ZMod N) - 1 := by
        have h1 : 2 * r - 1 + 1 = 2 * r := by omega
        have h2 := congrArg (Nat.cast (R := ZMod N)) h1
        push_cast at h2; linear_combination h2
      rw [hcast, hQsum, hsplit_g, hsplit_sg]
      dsimp [s] at hK hq_eq' ⊢
      linear_combination hK - hsh + hg0_eq + 2 * hq_eq' - hgr1
    let P : Multiset (ZMod N) :=
      Multiset.replicate 2 (g (r + 1)) + Multiset.replicate 4 (g r) + Multiset.replicate (2 * r - 1) p
    have hPA : ∀ z ∈ P, z ∈ A := by
      intro z hz
      simp only [P, Multiset.mem_add, Multiset.mem_replicate] at hz
      rcases hz with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩
      · exact hW'A (hg_in (r + 1) (by omega))
      · exact hW'A (hg_in r (by omega))
      · exact hpA
    have hmeq := multiset_eq_of_valid hv P hPA Q hQA
      (by simp only [P, Multiset.card_add, Multiset.card_replicate]; omega)
      (by simp only [P, Multiset.sum_add, Multiset.sum_replicate, nsmul_eq_mul]; push_cast; exact hsum_final)
    have hcnt : P.count (g (r + 1)) = Q.val.count (g (r + 1)) := by rw [hmeq]
    have h1 : 2 ≤ P.count (g (r + 1)) := by
      simp only [P, Multiset.count_add, Multiset.count_replicate_self]; omega
    have h2 : Q.val.count (g (r + 1)) ≤ 1 := Multiset.nodup_iff_count_le_one.1 Q.nodup _
    omega

/-- Sharpened `U`-Gap Theorem (`n ≥ 7`): either `U_ord = 0` or `#A ≤ U_ord` (i.e. `U ≥ ⌈n / 2⌉`). -/
private lemma u_gap_theorem {N : ℕ} (hodd : N % 2 = 1) {A : Finset (ZMod N)}
    (hv : IsValidMod A) (hn7 : 7 ≤ #A) :
    #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) = 0 ∨
    #A ≤ #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) := by
  by_contra h
  rw [not_or] at h
  obtain ⟨p, hpA, q, hqA, hpq, hpqU, W', hW'A, hpW, hqW, hW'3, htight, hW'L, hW'pq⟩ :=
    exists_large_common_L_clique hodd hn7 (Nat.pos_of_ne_zero h.1) (Nat.lt_of_not_ge h.2)
  obtain ⟨p', q', hsw, ε, hε, C, hV, hT⟩ :=
    clique_dichotomy_of_U_edge hodd hv hW'A hW'3 hpA hqA hpq hpW hqW hpqU hW'L hW'pq
  rcases hsw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases hε with rfl | rfl
    · exact kill_outlier_tight_pos hodd hv hW'A hW'3 hpA hqA hpq hpW hqW hV hT htight
    · exact kill_outlier_tight_neg hodd hv hW'A hW'3 hpA hqA hpq hpW hqW hV hT htight
  · rcases hε with rfl | rfl
    · exact kill_outlier_tight_pos hodd hv hW'A hW'3 hqA hpA hpq.symm hqW hpW hV hT htight
    · exact kill_outlier_tight_neg hodd hv hW'A hW'3 hqA hpA hpq.symm hqW hpW hV hT htight

/-! ### Section 7: Closing `n = 7`, `n = 8`, `n = 9, 10` (from `H1`), and Final Reduction -/

private lemma U_ord_even {N : ℕ} (hodd : N % 2 = 1) (A : Finset (ZMod N)) :
    Even #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) := by
  have : NeZero N := ⟨by omega⟩
  apply even_card_of_swap_inv
  rintro ⟨a, b⟩ hp
  rcases Finset.mem_filter.1 hp with ⟨hpO, hUa⟩
  rcases Finset.mem_offDiag.1 hpO with ⟨h1, h2, hne⟩
  refine ⟨Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨h2, h1, hne.symm⟩, ?_⟩, ?_⟩
  · rintro ⟨u, hu, v, hv', heq⟩
    exact hUa ⟨v, hv', u, hu, by dsimp [Prod.swap] at heq; linear_combination -heq⟩
  · intro h; exact hne (Prod.mk.inj h).1.symm

/-! ### New: the level-five bound when `U = 0` -/

/-- Adding one element of `B` to a multiset whose sum lies in `X`. -/
private lemma sum_mem_of_card_succ {N : ℕ} {B X : Finset (ZMod N)} (k : ℕ)
    (hX : ∀ Q : Multiset (ZMod N), (∀ x ∈ Q, x ∈ B) → Q.card = k → Q.sum ∈ X) :
    ∀ P : Multiset (ZMod N), (∀ x ∈ P, x ∈ B) → P.card = k + 1 → P.sum ∈ X + B := by
  classical
  intro P hP hc
  obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.1 (by omega : 0 < P.card)
  have hcard : (P.erase a).card = k := by
    have h := Multiset.card_erase_add_one ha
    omega
  have hsum : P.sum = (P.erase a).sum + a := by
    have h := Multiset.sum_cons a (P.erase a)
    rw [Multiset.cons_erase ha] at h
    rw [h, add_comm]
  rw [hsum]
  exact Finset.mem_add.2 ⟨(P.erase a).sum,
    hX _ (fun x hx => hP x (Multiset.mem_of_mem_erase hx)) hcard, a, hP a ha, rfl⟩

/-- A multiset of five elements of `B` has its sum in `B + B + B + B + B`. -/
private lemma multiset_sum_mem_five {N : ℕ} {B : Finset (ZMod N)} (P : Multiset (ZMod N))
    (hP : ∀ x ∈ P, x ∈ B) (hc : P.card = 5) : P.sum ∈ B + B + B + B + B := by
  have h1 : ∀ Q : Multiset (ZMod N), (∀ x ∈ Q, x ∈ B) → Q.card = 1 → Q.sum ∈ B := by
    intro Q hQ hQc
    obtain ⟨a, rfl⟩ := Multiset.card_eq_one.1 hQc
    simpa using hQ a (Multiset.mem_singleton_self a)
  have h2 := sum_mem_of_card_succ 1 h1
  have h3 := sum_mem_of_card_succ 2 h2
  have h4 := sum_mem_of_card_succ 3 h3
  exact sum_mem_of_card_succ 4 h4 P hP hc

/-- A translate of `A` has a five-fold sumset no larger than that of `A`. -/
private lemma card_sum5_translate_le {N : ℕ} (A : Finset (ZMod N)) (C : ZMod N) :
    #((A.image fun x => x + C) + (A.image fun x => x + C) + (A.image fun x => x + C) +
      (A.image fun x => x + C) + (A.image fun x => x + C)) ≤ #(A + A + A + A + A) := by
  classical
  let B := A.image fun x => x + C
  have hsub : B + B + B + B + B ⊆ (A + A + A + A + A).image (fun x => x + 5 * C) := by
    intro g hg
    rcases Finset.mem_add.1 hg with ⟨g4, hg4, b5, hb5, rfl⟩
    rcases Finset.mem_add.1 hg4 with ⟨g3, hg3, b4, hb4, rfl⟩
    rcases Finset.mem_add.1 hg3 with ⟨g2, hg2, b3, hb3, rfl⟩
    rcases Finset.mem_add.1 hg2 with ⟨b1, hb1, b2, hb2, rfl⟩
    rcases Finset.mem_image.1 hb1 with ⟨a1, ha1, rfl⟩
    rcases Finset.mem_image.1 hb2 with ⟨a2, ha2, rfl⟩
    rcases Finset.mem_image.1 hb3 with ⟨a3, ha3, rfl⟩
    rcases Finset.mem_image.1 hb4 with ⟨a4, ha4, rfl⟩
    rcases Finset.mem_image.1 hb5 with ⟨a5, ha5, rfl⟩
    refine Finset.mem_image.2 ⟨a1 + a2 + a3 + a4 + a5, ?_, by ring⟩
    exact Finset.add_mem_add (Finset.add_mem_add (Finset.add_mem_add
      (Finset.add_mem_add ha1 ha2) ha3) ha4) ha5
  calc #(B + B + B + B + B) ≤ #((A + A + A + A + A).image (fun x => x + 5 * C)) :=
        Finset.card_le_card hsub
    _ ≤ #(A + A + A + A + A) := Finset.card_image_le

/-- The nonempty subsets with at most five elements: `C(n,1) + ... + C(n,5)` of them. -/
private lemma card_small_subsets {α : Type*} [DecidableEq α] (B : Finset α) :
    #((Finset.Icc 1 5).biUnion fun j => B.powersetCard j) =
      ∑ j ∈ Finset.Icc 1 5, (#B).choose j := by
  rw [Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun j _ => Finset.card_powersetCard j B
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro T hTi hTj
    exact hij ((Finset.mem_powersetCard.1 hTi).2.symm.trans (Finset.mem_powersetCard.1 hTj).2)

/-- `U = 0` gives the level-five bound `|5A| ≥ C(n,1) + ... + C(n,5)` (odd `N`, `#A ≥ 4`). -/
private lemma card_sum5_of_U_eq_zero {N : ℕ} (hodd : N % 2 = 1) {A : Finset (ZMod N)}
    (hv : IsValidMod A) (hn4 : 4 ≤ #A)
    (hU0 : #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) = 0) :
    ∑ j ∈ Finset.Icc 1 5, (#A).choose j ≤ #(A + A + A + A + A) := by
  classical
  have : NeZero N := ⟨by omega⟩
  have hAL : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∃ u ∈ A, ∃ v ∈ A, 2 * (x - y) = u - v := by
    intro x hx y hy hxy
    by_contra hno
    have hmem : (x, y) ∈ A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v :=
      Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨hx, hy, hxy⟩, hno⟩
    have : 0 < #(A.offDiag.filter fun p => ¬ ∃ u ∈ A, ∃ v ∈ A, 2 * (p.1 - p.2) = u - v) :=
      Finset.card_pos.2 ⟨(x, y), hmem⟩
    omega
  rcases L_clique_class hodd hv A (Finset.Subset.refl A) (by omega) hAL with
    ⟨ε, hε, C, hV⟩ | ⟨p, hpA, ε, hε, C, hV, hT⟩
  · rcases hε with rfl | rfl
    · -- ε = 1: the translate `B = A + C` is closed under doubling.
      let B := A.image (fun x => x + C)
      have hBcard : #B = #A :=
        Finset.card_image_of_injective A (fun a b h => by linear_combination h)
      have hvB : IsValidMod B := isValidMod_translate hv C
      have hclosed : ∀ x ∈ B, 2 * x ∈ B := by
        intro x hx
        rcases Finset.mem_image.1 hx with ⟨a, haA, rfl⟩
        exact Finset.mem_image.2 ⟨2 * 1 * a + C, hV a haA, by ring⟩
      have hinj : Set.InjOn (fun S : Finset (ZMod N) => ∑ x ∈ S, x)
          ((B.powerset.erase ∅) : Set (Finset (ZMod N))) := by
        intro S1 hS1 S2 hS2 hsum
        rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_powerset] at hS1 hS2
        by_cases hceq : #S1 = #S2
        · exact Finset.val_injective (multiset_eq_of_valid hvB S1.val
            (fun x hx => hS1.2 hx) S2 hS2.2 (by rw [Finset.card_val, hceq])
            (by rw [finset_val_sum]; exact hsum))
        · exfalso
          rcases lt_or_gt_of_ne hceq with hlt | hgt
          · have hne1 : S1.val ≠ 0 := by intro h; exact hS1.1 (Finset.val_eq_zero.1 h)
            obtain ⟨P, hPB, hPc, hPs, hPnd⟩ := multiset_split_of_two_closed hodd hclosed
              (#S2 - #S1) (by omega) S1.val (fun x hx => hS1.2 hx) hne1
            have hmeq := multiset_eq_of_valid hvB P hPB S2 hS2.2
              (by rw [hPc, Finset.card_val]; omega)
              (by rw [hPs, finset_val_sum]; exact hsum)
            exact hPnd (hmeq ▸ S2.nodup)
          · have hne2 : S2.val ≠ 0 := by intro h; exact hS2.1 (Finset.val_eq_zero.1 h)
            obtain ⟨P, hPB, hPc, hPs, hPnd⟩ := multiset_split_of_two_closed hodd hclosed
              (#S1 - #S2) (by omega) S2.val (fun x hx => hS2.2 hx) hne2
            have hmeq := multiset_eq_of_valid hvB P hPB S1 hS1.2
              (by rw [hPc, Finset.card_val]; omega)
              (by rw [hPs, finset_val_sum]; exact hsum.symm)
            exact hPnd (hmeq ▸ S1.nodup)
      let S := (Finset.Icc 1 5).biUnion fun j => B.powersetCard j
      have hSmem : ∀ T ∈ S, T ⊆ B ∧ 1 ≤ #T ∧ #T ≤ 5 := by
        intro T hT
        rcases Finset.mem_biUnion.1 hT with ⟨j, hj, hTj⟩
        rw [Finset.mem_Icc] at hj
        rw [Finset.mem_powersetCard] at hTj
        exact ⟨hTj.1, by omega, by omega⟩
      have hSsub : S ⊆ B.powerset.erase ∅ := by
        intro T hT
        obtain ⟨hTB, hT1, _⟩ := hSmem T hT
        refine Finset.mem_erase.2 ⟨?_, Finset.mem_powerset.2 hTB⟩
        intro h
        rw [h, Finset.card_empty] at hT1
        omega
      have hSinj : Set.InjOn (fun T : Finset (ZMod N) => ∑ x ∈ T, x) (S : Set (Finset (ZMod N))) :=
        hinj.mono (by intro T hT; exact Finset.mem_coe.2 (hSsub (Finset.mem_coe.1 hT)))
      have himg : S.image (fun T => ∑ x ∈ T, x) ⊆ B + B + B + B + B := by
        intro g hg
        rcases Finset.mem_image.1 hg with ⟨T, hT, rfl⟩
        obtain ⟨hTB, hT1, hT5⟩ := hSmem T hT
        by_cases h5 : #T = 5
        · rw [← finset_val_sum]
          exact multiset_sum_mem_five T.val (fun x hx => hTB hx) (by rw [Finset.card_val, h5])
        · have hne : T.val ≠ 0 := by
            intro h
            have h0 : T = ∅ := Finset.val_eq_zero.1 h
            rw [h0, Finset.card_empty] at hT1
            omega
          obtain ⟨P, hPB, hPc, hPs, _⟩ := multiset_split_of_two_closed hodd hclosed
            (5 - #T) (by omega) T.val (fun x hx => hTB hx) hne
          rw [← finset_val_sum, ← hPs]
          exact multiset_sum_mem_five P hPB (by rw [hPc, Finset.card_val]; omega)
      calc ∑ j ∈ Finset.Icc 1 5, (#A).choose j
          = #S := by rw [card_small_subsets B, hBcard]
        _ = #(S.image fun T => ∑ x ∈ T, x) := (Finset.card_image_of_injOn hSinj).symm
        _ ≤ #(B + B + B + B + B) := Finset.card_le_card himg
        _ ≤ #(A + A + A + A + A) := card_sum5_translate_le A C
    · -- ε = -1: every `x ∈ A` satisfies `3 * x = C`, so `#A ≤ 3`.
      exfalso
      have hsub : A ⊆ A.filter (fun x => 3 * x = C) := fun x hx =>
        Finset.mem_filter.2 ⟨hx, vertex_induced_neg_fixed hodd hv (Finset.Subset.refl A) hV hx
          (hV x hx)⟩
      have hle3 : #A ≤ 3 :=
        le_trans (Finset.card_le_card hsub) (cyclic_three_torsion_le_three hodd A C)
      omega
  · -- An outlier `p` gives two disjoint images of `A.erase p` inside `A`.
    exfalso
    let W' := A.erase p
    let S := W'.image fun x => 2 * ε * x + C
    let T := W'.image fun y => 4 * ε * y + C - 2 * ε * p
    have hdj := outlier_disjoint_S_T (C := C) hodd hv (Finset.erase_subset p A)
      (Finset.erase_subset p A) hpA (Finset.notMem_erase p A) hε
    have hSA : S ⊆ A := fun g hg => by
      rcases Finset.mem_image.1 hg with ⟨x, hx, rfl⟩; exact hV x hx
    have hTA : T ⊆ A := fun g hg => by
      rcases Finset.mem_image.1 hg with ⟨x, hx, rfl⟩; exact hT x hx
    have hSc : #S = #W' := Finset.card_image_of_injective W' (fun a b h =>
      mul_two_eps_cancel hodd hε (by linear_combination h))
    have hTc : #T = #W' := Finset.card_image_of_injective W' (fun a b h =>
      mul_two_cancel hodd (mul_two_eps_cancel hodd hε (by linear_combination h)))
    have hle : #S + #T ≤ #A := by
      rw [← Finset.card_union_of_disjoint hdj]
      exact Finset.card_le_card (Finset.union_subset hSA hTA)
    have hW'c : #W' = #A - 1 := Finset.card_erase_of_mem hpA
    omega


/-! ### New: a fourth-order Bonferroni count over all 5-multisets with a repeated element -/

/-- For any map `f` on a finset `I`: `8 #I ≤ 20 #f(I) + #{(x, y) ∈ I², x ≠ y, f x = f y}`
(each fibre of size `m` satisfies `(m - 4) (m - 5) ≥ 0`). -/
private lemma bonferroni_map45 {α β : Type*} [DecidableEq α] [DecidableEq β]
    (I : Finset α) (f : α → β) :
    8 * #I ≤ 20 * #(I.image f) + #(I.offDiag.filter fun p => f p.1 = f p.2) := by
  classical
  have h1 : #I = ∑ g ∈ I.image f, #(I.filter fun x => f x = g) := Finset.card_eq_sum_card_image f I
  have h2 : #(I.offDiag.filter fun p => f p.1 = f p.2) =
      ∑ g ∈ I.image f, #((I.filter fun x => f x = g).offDiag) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p => f p.1) (t := I.image f)]
    · refine Finset.sum_congr rfl fun g _ => ?_
      congr 1
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag]
      constructor
      · rintro ⟨⟨⟨hx, hy, hxy⟩, he⟩, hg⟩
        exact ⟨⟨hx, hg⟩, ⟨hy, he ▸ hg⟩, hxy⟩
      · rintro ⟨⟨hx, hg⟩, ⟨hy, hg'⟩, hxy⟩
        exact ⟨⟨⟨hx, hy, hxy⟩, hg.trans hg'.symm⟩, hg⟩
    · intro p hp
      have hp' := (Finset.mem_filter.1 (Finset.mem_coe.1 hp)).1
      exact Finset.mem_coe.2 (Finset.mem_image_of_mem f (Finset.mem_offDiag.1 hp').1)
  have key : ∀ m : ℕ, 8 * m ≤ 20 + (m * m - m) := by
    intro m
    rcases Nat.lt_or_ge m 5 with h | h
    · interval_cases m <;> omega
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 5 := ⟨m - 5, by omega⟩
      have e : (k + 5) * (k + 5) = k * k + 10 * k + 25 := by ring
      rw [e]
      omega
  rw [h1, h2, Finset.mul_sum]
  have h20 : 20 * #(I.image f) = ∑ _g ∈ I.image f, 20 := by
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [h20, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun g _ => ?_
  rw [Finset.offDiag_card]
  exact key _

/-- `#(A.sym 5) = C(#A + 4, 5)` (stars and bars). -/
private lemma card_sym_five {N : ℕ} (A : Finset (ZMod N)) : #(A.sym 5) = (#A + 4).choose 5 := by
  classical
  have h1 := Finset.sym_map (n := 5) (Function.Embedding.subtype (· ∈ A)) A.attach
  rw [Finset.attach_map_val] at h1
  rw [h1, Finset.card_map, Finset.attach_eq_univ, Finset.sym_univ, Finset.card_univ,
    Sym.card_sym_eq_choose, Fintype.card_coe]
  rfl

/-- At most `C(#A, 5)` of the 5-multisets from `A` have no repeated element. -/
private lemma card_sym_five_nodup_le {N : ℕ} (A : Finset (ZMod N)) :
    #((A.sym 5).filter fun s : Sym (ZMod N) 5 => (s : Multiset (ZMod N)).Nodup) ≤ (#A).choose 5 := by
  classical
  rw [← Finset.card_powersetCard 5 A]
  refine Finset.card_le_card_of_injOn (fun s => (s : Multiset (ZMod N)).toFinset) ?_ ?_
  · intro s hs
    have hs' := Finset.mem_filter.1 (Finset.mem_coe.1 hs)
    refine Finset.mem_coe.2 (Finset.mem_powersetCard.2 ⟨fun x hx => ?_, ?_⟩)
    · exact Finset.mem_sym_iff.1 hs'.1 x (Multiset.mem_toFinset.1 hx)
    · rw [Multiset.toFinset_card_of_nodup hs'.2]
      exact s.2
  · intro s hs t ht hst
    have hs' := Finset.mem_filter.1 (Finset.mem_coe.1 hs)
    have ht' := Finset.mem_filter.1 (Finset.mem_coe.1 ht)
    apply Sym.coe_injective
    have h1 := congrArg Finset.val hst
    simp only [Multiset.toFinset_val, Multiset.dedup_eq_self.2 hs'.2,
      Multiset.dedup_eq_self.2 ht'.2] at h1
    exact h1

/-- The level-five Bonferroni bound. With `P` the number of ordered pairs of distinct
5-multisets from `A` with equal sums,
`20 C(n,5) + 8 C(n+4,5) ≤ 20 |5A| + P + 8 C(n,5)` for every valid `A` (any `N`). -/
private lemma bonferroni_five {N : ℕ} {A : Finset (ZMod N)} (hv : IsValidMod A) :
    20 * (#A).choose 5 + 8 * (#A + 4).choose 5 ≤
      20 * #(A + A + A + A + A) +
        #((A.sym 5).offDiag.filter fun p : Sym (ZMod N) 5 × Sym (ZMod N) 5 =>
          (p.1 : Multiset (ZMod N)).sum = (p.2 : Multiset (ZMod N)).sum) +
        8 * (#A).choose 5 := by
  classical
  let M := (A.sym 5).filter fun s : Sym (ZMod N) 5 => ¬ (s : Multiset (ZMod N)).Nodup
  let K := (A.sym 5).filter fun s : Sym (ZMod N) 5 => (s : Multiset (ZMod N)).Nodup
  have hMK : #K + #M = #(A.sym 5) :=
    Finset.card_filter_add_card_filter_not (s := A.sym 5)
      (fun s : Sym (ZMod N) 5 => (s : Multiset (ZMod N)).Nodup)
  have hK : #K ≤ (#A).choose 5 := card_sym_five_nodup_le A
  have hsym := card_sym_five A
  have hbon := bonferroni_map45 M (fun s : Sym (ZMod N) 5 => (s : Multiset (ZMod N)).sum)
  have hPmono : #(M.offDiag.filter fun p : Sym (ZMod N) 5 × Sym (ZMod N) 5 =>
        (p.1 : Multiset (ZMod N)).sum = (p.2 : Multiset (ZMod N)).sum) ≤
      #((A.sym 5).offDiag.filter fun p : Sym (ZMod N) 5 × Sym (ZMod N) 5 =>
        (p.1 : Multiset (ZMod N)).sum = (p.2 : Multiset (ZMod N)).sum) := by
    apply Finset.card_le_card
    intro p hp
    rw [Finset.mem_filter] at hp ⊢
    refine ⟨?_, hp.2⟩
    rw [Finset.mem_offDiag] at hp ⊢
    exact ⟨(Finset.mem_filter.1 hp.1.1).1, (Finset.mem_filter.1 hp.1.2.1).1, hp.1.2.2⟩
  let S5 := (A.powersetCard 5).image fun T => ∑ x ∈ T, x
  let R := M.image fun s : Sym (ZMod N) 5 => (s : Multiset (ZMod N)).sum
  have hS5 : #S5 = (#A).choose 5 := card_powersetCard_sum hv 5
  have hdj : Disjoint S5 R := by
    rw [Finset.disjoint_left]
    intro g hg1 hg2
    rcases Finset.mem_image.1 hg1 with ⟨T, hT, rfl⟩
    rcases Finset.mem_image.1 hg2 with ⟨s, hs, hsT⟩
    rw [Finset.mem_powersetCard] at hT
    have hs' := Finset.mem_filter.1 hs
    have hmeq := multiset_eq_of_valid hv (s : Multiset (ZMod N))
      (fun x hx => Finset.mem_sym_iff.1 hs'.1 x hx) T hT.1
      (by rw [hT.2]; exact s.2) hsT
    exact hs'.2 (hmeq ▸ T.nodup)
  have hsub : S5 ∪ R ⊆ A + A + A + A + A := by
    intro g hg
    rcases Finset.mem_union.1 hg with hg | hg
    · rcases Finset.mem_image.1 hg with ⟨T, hT, rfl⟩
      rw [Finset.mem_powersetCard] at hT
      rw [← finset_val_sum]
      exact multiset_sum_mem_five T.val (fun x hx => hT.1 hx) (by rw [Finset.card_val, hT.2])
    · rcases Finset.mem_image.1 hg with ⟨s, hs, rfl⟩
      exact multiset_sum_mem_five (s : Multiset (ZMod N))
        (fun x hx => Finset.mem_sym_iff.1 (Finset.mem_filter.1 hs).1 x hx) s.2
  have h5 : #S5 + #R ≤ #(A + A + A + A + A) := by
    rw [← Finset.card_union_of_disjoint hdj]
    exact Finset.card_le_card hsub
  have hbon' : 8 * #M ≤ 20 * #R + #(M.offDiag.filter fun p : Sym (ZMod N) 5 × Sym (ZMod N) 5 =>
      (p.1 : Multiset (ZMod N)).sum = (p.2 : Multiset (ZMod N)).sum) := hbon
  omega

end

/-- `H1` and `H2` give the level-five bound for `n = 9, 10`. The case `U = 0` is proved above.
Otherwise the `U`-gap theorem and the parity of `U` give `U ≥ 10`; if then the number of colliding
pairs of 5-multisets is at most `4207` (`n = 9`) or `6319` (`n = 10`), `bonferroni_five` gives
the bound, and in the remaining case `H1` or `H2` applies. -/
theorem main : H1 → H2 → OMA.R_Arxiv_2607_08366_min_modulus_R1_H1_R2.H1 := by
  intro h1 h2 n N hn hodd A hAn hv
  rcases u_gap_theorem hodd hv (by omega) with hU0 | hUge
  · rw [← hAn]
    exact card_sum5_of_U_eq_zero hodd hv (by omega) hU0
  · rcases U_ord_even hodd A with ⟨U, hUe⟩
    have hb := bonferroni_five hv
    rcases hn with rfl | rfl
    · have hI5 : ∑ j ∈ Finset.Icc 1 5, Nat.choose 9 j = 381 := by decide
      have c1 : Nat.choose 9 5 = 126 := by decide
      have c2 : Nat.choose (9 + 4) 5 = 1287 := by decide
      rw [hI5]
      rw [hAn, c1, c2] at hb
      by_cases hP : #((A.sym 5).offDiag.filter fun p : Sym (ZMod N) 5 × Sym (ZMod N) 5 =>
          (p.1 : Multiset (ZMod N)).sum = (p.2 : Multiset (ZMod N)).sum) ≤ 4207
      · omega
      · exact h1 N hodd A hAn hv (by omega) (by omega)
    · have hI5 : ∑ j ∈ Finset.Icc 1 5, Nat.choose 10 j = 637 := by decide
      have c1 : Nat.choose 10 5 = 252 := by decide
      have c2 : Nat.choose (10 + 4) 5 = 2002 := by decide
      rw [hI5]
      rw [hAn, c1, c2] at hb
      by_cases hP : #((A.sym 5).offDiag.filter fun p : Sym (ZMod N) 5 × Sym (ZMod N) 5 =>
          (p.1 : Multiset (ZMod N)).sum = (p.2 : Multiset (ZMod N)).sum) ≤ 6319
      · omega
      · exact h2 N hodd A hAn hv (by omega) (by omega)

end OMA.R_Arxiv_2607_08366_min_modulus_R1_H1_R2_H1_R2
