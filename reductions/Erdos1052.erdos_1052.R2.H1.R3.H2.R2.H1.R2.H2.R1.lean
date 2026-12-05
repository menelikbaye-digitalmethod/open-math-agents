import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R2

/-!
For an odd simple prime x, let its children be the odd simple divisors of
x+1. A set of simple children has at most as many parents as children.
Parents using a retained prime have total cardinality at most Ω(c).
Consequently, the total loss in the first h+1 reverse layers of any set
of boundary primes E is at most (h+1)|E|, even if components omitted from
the fixed product have arbitrarily large bases or exponents.

H1 counts only odd-valuation Mersenne rows. An even-valuation Mersenne
row can only be 3. The entire even-valuation contribution is bounded by
max(3,v₃(c)) unless 3 itself is omitted. H2 asks about a matching after all rows
near a small prime, a Mersenne row or an expenditure from c have been
removed. The search depth and small-prime cutoff may grow with its bound.
The one-step column budget is from #47198. The related #46292 charges
negative ternary children in a fixed exponent-five family.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R2_H2_R1

open Finset

def H1 : Prop :=
  ∀ c : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let P := n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)
    let R := n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r ≠ 1)
    4 ≤ P.card → ∀ U : Finset ℕ, U ⊆ R → (∏ r ∈ U, r ^ n.factorization r) = c →
      (∀ i ∈ U, ∀ j ∈ R \ U, i ^ n.factorization i ≤ j ^ n.factorization j) →
      (R \ U).Nonempty → (∀ r ∈ R \ U, A < r ^ n.factorization r) →
      (P.filter (fun q => 4 ∣ q+1 ∧ ordCompl[2] (q+1) = 1 ∧
        ¬ Even ((q+1).factorization 2))).card ≤ A

def H2 : Prop :=
  ∀ c : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let P := n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)
    let R := n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r ≠ 1)
    4 ≤ P.card → ∀ U : Finset ℕ, U ⊆ R → (∏ r ∈ U, r ^ n.factorization r) = c →
      (∀ i ∈ U, ∀ j ∈ R \ U, i ^ n.factorization i ≤ j ^ n.factorization j) →
      (R \ U).Nonempty → (∀ r ∈ R \ U, B < r ^ n.factorization r) →
      let parents := fun S : Finset ℕ => P.filter (fun x => ∃ y ∈ S, y ∣ x+1)
      let boundary := ((P.filter (fun x => x ≤ B+3)) ∪
        (P.filter (fun x => 4 ∣ x+1 ∧ ordCompl[2] (x+1) = 1))) ∪ parents U
      ∀ D : Finset ℕ, D ⊆ P →
        (∀ q ∈ D, 4 ∣ q+1 ∧ ordCompl[2] (q+1) ∈ P) →
        (D : Set ℕ).InjOn (fun q => ordCompl[2] (q+1)) →
        (∀ q ∈ D, Even ((q+1).factorization 2) → 3 ∈ R \ U) →
        (∀ q ∈ D, ∀ j ≤ B+1, ordCompl[2] (q+1) ∉ parents^[j] boundary) →
        D.card ≤ B

/-- Each parent uses at least one valuation unit of one of its children. -/
theorem parents_budget {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) {P S : Finset ℕ}
    (hP : ∀ q ∈ P, q ∈ n.primeFactors ∧ n.factorization q = 1)
    (hS : ∀ r ∈ S, r.Prime ∧ r ≠ 2) :
    (P.filter (fun q => ∃ r ∈ S, r ∣ q+1)).card ≤ ∑ r ∈ S, n.factorization r := by
  classical
  let T := P.filter (fun q => ∃ r ∈ S, r ∣ q+1)
  have row (q : ℕ) (hq : q ∈ T) : 1 ≤ ∑ r ∈ S, (q+1).factorization r := by
    obtain ⟨r, hr, hd⟩ := (mem_filter.mp hq).2
    exact ((hS r hr).1.factorization_pos_of_dvd (Nat.succ_ne_zero q) hd).trans_le
      (single_le_sum (f := fun r => (q+1).factorization r) (fun _ _ => Nat.zero_le _) hr)
  calc
    T.card = ∑ _q ∈ T, (1 : ℕ) := by simp
    _ ≤ ∑ q ∈ T, ∑ r ∈ S, (q+1).factorization r := sum_le_sum row
    _ = ∑ r ∈ S, ∑ q ∈ T, (q+1).factorization r := sum_comm
    _ ≤ _ := sum_le_sum fun r hr =>
      OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2.valuation_budget hn
        (fun q hq => hP q (mem_filter.mp hq).1) (hS r hr).2

/-- An even power of two is one modulo three. -/
theorem even_shift_mod_three {q : ℕ} (hv : Even ((q+1).factorization 2)) :
    (q+1)%3 = (ordCompl[2] (q+1))%3 := by
  obtain ⟨k, hk⟩ := hv
  have hp : (2 ^ (q+1).factorization 2) % 3 = 1 := by
    rw [show (q+1).factorization 2 = 2*k by omega, pow_mul, Nat.pow_mod]
    norm_num
  calc
    (q+1)%3 = (2^(q+1).factorization 2 * ordCompl[2] (q+1))%3 :=
      congrArg (fun x : ℕ => x%3) (Nat.ordProj_mul_ordCompl_eq_self _ _).symm
    _ = _ := by rw [Nat.mul_mod, hp, one_mul, Nat.mod_mod]

theorem even_mersenne_three {q : ℕ} (hq : q.Prime)
    (hm : ordCompl[2] (q+1) = 1) (hv : Even ((q+1).factorization 2)) : q = 3 := by
  have h := even_shift_mod_three hv
  rw [hm] at h
  exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp (by omega)).symm

theorem even_child_three {q : ℕ} (hq : q.Prime)
    (hr : (ordCompl[2] (q+1)).Prime) (hv : Even ((q+1).factorization 2)) :
    ordCompl[2] (q+1) = 3 ∨ 3 ∣ ordCompl[2] (q+1) + 1 := by
  have he := even_shift_mod_three hv
  by_cases hd : 3 ∣ ordCompl[2] (q+1)
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp hd).symm
  · right
    by_contra hnot
    have h3 : q=3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp (by omega)).symm
    subst q
    have eq : ordCompl[2] (3+1) = 1 := Nat.ordCompl_self_pow (k := 2) Nat.prime_two
    rw [eq] at hr
    exact Nat.not_prime_one hr

/-- Count all even-valuation Mersenne rows and every matched even-valuation edge.
Only the simple prime 3 can be both an exceptional end and a Mersenne row. -/
theorem even_charge {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) {P D : Finset ℕ}
    (hP : ∀ q ∈ P, q ∈ n.primeFactors ∧ n.factorization q = 1) (sub : D ⊆ P)
    (edge : ∀ q ∈ D, ordCompl[2] (q+1) ∈ P ∧ Even ((q+1).factorization 2))
    (inj : (D : Set ℕ).InjOn (fun q => ordCompl[2] (q+1))) :
    (P.filter (fun q => 4 ∣ q+1 ∧ ordCompl[2] (q+1)=1 ∧
      Even ((q+1).factorization 2))).card + D.card ≤
      n.factorization 3 + 2 * (P ∩ {3}).card := by
  classical
  let X := P ∩ {3}
  let Y := P.filter (fun r => ∃ p ∈ ({3} : Finset ℕ), p ∣ r+1)
  have hy : Y.card ≤ n.factorization 3 := by
    have h := parents_budget (S := {3}) hn hP (fun p hp => by
      simp only [mem_singleton] at hp
      subst p
      exact ⟨Nat.prime_three, by decide⟩)
    simpa only [Y, sum_singleton] using h
  have hm : P.filter (fun q => 4 ∣ q+1 ∧ ordCompl[2] (q+1)=1 ∧
      Even ((q+1).factorization 2)) ⊆ X := by
    intro q h
    obtain ⟨hp, _, he, hv⟩ := mem_filter.mp h
    exact mem_inter.mpr ⟨hp, mem_singleton.mpr
      (even_mersenne_three (Nat.prime_of_mem_primeFactors (hP q hp).1) he hv)⟩
  have ds : D.card ≤ (X ∪ Y).card := by
    apply card_le_card_of_injOn (fun q => ordCompl[2] (q+1)) _ inj
    intro q hq
    obtain ⟨hr, hv⟩ := edge q hq
    rcases even_child_three (Nat.prime_of_mem_primeFactors (hP q (sub hq)).1)
        (Nat.prime_of_mem_primeFactors (hP _ hr).1) hv with eq | hd
    · exact mem_union_left _ (mem_inter.mpr ⟨hr, mem_singleton.mpr eq⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hr, 3, mem_singleton_self 3, hd⟩)
  have e := card_le_card hm
  have d := ds.trans (card_union_le X Y)
  change _ ≤ n.factorization 3 + 2*X.card
  omega

/-- When the 3-component is retained, absent, or simple, the even-valuation
part of the exact leaf is bounded by max(3, v₃(c)), with no dependence on
the other omitted components or their number. -/
theorem even_cutoff {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    let P := n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)
    let R := n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r ≠ 1)
    ∀ U ⊆ R, 3 ∉ R \ U → ∀ D ⊆ P,
      (∀ q ∈ D, ordCompl[2] (q+1) ∈ P ∧ Even ((q+1).factorization 2)) →
      (D : Set ℕ).InjOn (fun q => ordCompl[2] (q+1)) →
      (P.filter (fun q => 4 ∣ q+1 ∧ ordCompl[2] (q+1)=1 ∧
        Even ((q+1).factorization 2))).card + D.card ≤
        max 3 ((∏ r ∈ U, r ^ n.factorization r).factorization 3) := by
  classical
  intro P R U hU missing D sub edge inj
  have hP (q : ℕ) (hq : q ∈ P) : q ∈ n.primeFactors ∧ n.factorization q = 1 :=
    ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2.2⟩
  have h := even_charge hn hP sub edge inj
  have le1 : (P ∩ {3}).card ≤ 1 := by
    simpa using (card_le_card (inter_subset_right : P ∩ {3} ⊆ ({3} : Finset ℕ)))
  by_cases simple : 3 ∈ P
  · rw [(hP 3 simple).2] at h
    exact (by omega : _ ≤ 3).trans (le_max_left _ _)
  · have empty : P ∩ {3} = ∅ := by
      ext x
      simp only [mem_inter, mem_singleton, Finset.notMem_empty, iff_false]
      rintro ⟨hp,rfl⟩
      exact simple hp
    rw [empty, card_empty, mul_zero, add_zero] at h
    by_cases kept : 3 ∈ U
    · have hUn : U ⊆ n.primeFactors := hU.trans (filter_subset _ _)
      rw [OMA.R_Erdos1052_erdos_1052_R2.factorization_ppart hUn, if_pos kept]
      exact h.trans (le_max_right _ _)
    · have absent : ¬3 ∣ n := by
        intro hd
        have hf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, hd, hn.2.ne'⟩
        have hr : 3 ∈ R := mem_filter.mpr ⟨hf, by decide, fun he =>
          simple (mem_filter.mpr ⟨hf, by decide, he⟩)⟩
        exact missing (mem_sdiff.mpr ⟨hr, kept⟩)
      rw [Nat.factorization_eq_zero_of_not_dvd absent] at h
      exact h.trans (Nat.zero_le _)

/-- A simple child has only one valuation unit at every layer. -/
theorem layer_loss {P E : Finset ℕ} {f : Finset ℕ → Finset ℕ}
    (hE : E ⊆ P) (inside : ∀ S, f S ⊆ P)
    (cost : ∀ S ⊆ P, (f S).card ≤ S.card) (L : ℕ) :
    ((range L).biUnion (fun j => f^[j] E)).card ≤ L * E.card := by
  have layer (j : ℕ) : f^[j] E ⊆ P ∧ (f^[j] E).card ≤ E.card := by
    induction j with
    | zero => exact ⟨hE, le_rfl⟩
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨inside _, (cost _ ih.1).trans ih.2⟩
  simpa using card_biUnion_le_card_mul (range L) (fun j => f^[j] E) E.card
    (fun j _ => (layer j).2)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R2.H2 := by
  classical
  intro mersenne deep c
  obtain ⟨A, hA⟩ := mersenne c
  obtain ⟨B, hB⟩ := deep c
  let k := ArithmeticFunction.cardFactors c
  let cap := B+4+(A+1)+k
  let ternary := max 3 (c.factorization 3)
  let N := (A+1)+B+ternary+(B+2)*cap
  refine ⟨N, ?_⟩
  intro n hn P R hfour U hU core order ne large D sub edge inj
  have aN : A ≤ N := by dsimp [N]; omega
  have bN : B ≤ N := by dsimp [N]; omega
  let M := P.filter (fun q => 4 ∣ q+1 ∧ ordCompl[2] (q+1) = 1)
  let small := P.filter (fun q => q ≤ B+3)
  let up := fun S : Finset ℕ => P.filter (fun x => ∃ y ∈ S, y ∣ x+1)
  let E := (small ∪ M) ∪ up U
  let Z := (range (B+2)).biUnion (fun j => up^[j] E)
  let child := fun q : ℕ => ordCompl[2] (q+1)
  have hP (q : ℕ) (hq : q ∈ P) : q ∈ n.primeFactors ∧ n.factorization q = 1 :=
    ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2.2⟩
  have hm : M.card ≤ A+1 := by
    let O := P.filter (fun q => 4 ∣ q+1 ∧ ordCompl[2] (q+1) = 1 ∧ ¬ Even ((q+1).factorization 2))
    have ho : O.card ≤ A := hA n hn hfour U hU core order ne (fun r hr => aN.trans_lt (large r hr))
    have incl : M ⊆ O ∪ {3} := by
      intro q hq
      obtain ⟨mem, h4, pure⟩ := mem_filter.mp hq
      by_cases he : Even ((q+1).factorization 2)
      · exact mem_union_right _ (mem_singleton.mpr
          (even_mersenne_three (Nat.prime_of_mem_primeFactors (hP q mem).1) pure he))
      · exact mem_union_left _ (mem_filter.mpr ⟨mem, h4, pure, he⟩)
    have b := (card_le_card incl).trans (card_union_le _ _)
    simpa using b.trans (Nat.add_le_add_right ho _)
  have hUn : U ⊆ n.primeFactors := hU.trans (filter_subset _ _)
  have costU : ∑ r ∈ U, n.factorization r = k := by
    dsimp only [k]
    rw [ArithmeticFunction.cardFactors_eq_sum_factorization]
    change _ = ∑ r ∈ c.primeFactors, c.factorization r
    rw [← core, OMA.R_Erdos1052_erdos_1052_R2.primeFactors_ppart hUn]
    exact sum_congr rfl fun r hr => by
      rw [OMA.R_Erdos1052_erdos_1052_R2.factorization_ppart hUn, if_pos hr]
  have paid : (up U).card ≤ k := (parents_budget hn hP
    (fun r hr => ⟨Nat.prime_of_mem_primeFactors (hUn hr), (mem_filter.mp (hU hr)).2.1⟩)).trans costU.le
  have low : small ⊆ range (B+4) := fun q hq => mem_range.mpr (by have := (mem_filter.mp hq).2; omega)
  have hs : small.card ≤ B+4 := by simpa using card_le_card low
  have sizeE : E.card ≤ cap := by
    have h₁ := card_union_le small M
    have h₂ := card_union_le (small ∪ M) (up U)
    dsimp only [E, cap]
    omega
  have inside (S : Finset ℕ) : up S ⊆ P := filter_subset _ _
  have boundary : E ⊆ P := union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (inside _)
  have contract (S : Finset ℕ) (hS : S ⊆ P) : (up S).card ≤ S.card := by
    have hc := parents_budget hn hP (fun r hr =>
      ⟨Nat.prime_of_mem_primeFactors (hP r (hS hr)).1, (mem_filter.mp (hS hr)).2.1⟩)
    calc
      (up S).card ≤ ∑ r ∈ S, n.factorization r := hc
      _ = ∑ _r ∈ S, (1 : ℕ) := sum_congr rfl fun r hr => (hP r (hS hr)).2
      _ = _ := by simp
  have boundZ : Z.card ≤ (B+2)*cap :=
    (layer_loss boundary inside contract (B+2)).trans (Nat.mul_le_mul_left _ sizeE)
  let near := D.filter (fun q => child q ∈ Z)
  let far := D.filter (fun q => child q ∉ Z)
  have costNear : near.card ≤ Z.card :=
    card_le_card_of_injOn child (fun q hq => (mem_filter.mp hq).2)
      (fun _ hx _ hy hxy => inj (mem_filter.mp hx).1 (mem_filter.mp hy).1 hxy)
  let keep := fun q : ℕ => Even ((q+1).factorization 2) → 3 ∈ R \ U
  let rest := far.filter keep
  let ev := far.filter (fun q => ¬ keep q)
  have toD {q : ℕ} (hq : q ∈ rest) : q ∈ D :=
    (mem_filter.mp (mem_filter.mp hq).1).1
  have costRest : rest.card ≤ B := by
    apply hB n hn hfour U hU core order ne (fun r hr => bN.trans_lt (large r hr)) rest
      (fun _ hq => sub (toD hq)) (fun q hq => edge q (toD hq))
      (fun _ hx _ hy eq => inj (toD hx) (toD hy) eq)
      (fun _ hq => (mem_filter.mp hq).2)
    intro q hq j hj hit
    apply (mem_filter.mp (mem_filter.mp hq).1).2
    exact mem_biUnion.mpr ⟨j, mem_range.mpr (by omega), hit⟩
  have costEv : ev.card ≤ ternary := by
    by_cases lost : 3 ∈ R \ U
    · have empty : ev = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro q hq
        exact (mem_filter.mp hq).2 (fun _ => lost)
      simp [empty]
    · have esub {q : ℕ} (hq : q ∈ ev) : q ∈ D :=
        (mem_filter.mp (mem_filter.mp hq).1).1
      have budget := even_cutoff hn U hU lost ev (fun _ hq => sub (esub hq))
        (fun q hq => ⟨(edge q (esub hq)).2, by
          by_contra h
          exact (mem_filter.mp hq).2 (fun he => False.elim (h he))⟩)
        (fun _ hx _ hy eq => inj (esub hx) (esub hy) eq)
      rw [core] at budget
      dsimp only [ternary]
      omega
  have costFar : far.card ≤ B+ternary := by
    have hsplit : rest.card + ev.card = far.card := card_filter_add_card_filter_not keep
    omega
  have split : near.card + far.card = D.card := card_filter_add_card_filter_not (fun q => child q ∈ Z)
  change M.card + D.card ≤ N
  dsimp only [N]
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R2_H2_R1
