import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3

/-!
# Rooted-tree leaf-branching equivalence for one seed prime's descendants

Reduction of `Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H2` (bounding the number of
Mersenne primes `q ∈ S` with `ordCompl[2] (1 + q) = 1` reachable from a seed
prime `r ∣ 2^a + 1` for a fixed odd powerful core `c`).

From the balance equation `u * ∏_{p ∈ S} (1 + p) = 2 * (2^a * c) * ∏_{p ∈ S} p`,
every `q ∈ S` appears with valuation `1` on the right-hand side. Consequently:
1. Every `q ∈ S` divides `1 + p` for at most one `p ∈ S` (disjoint child sets),
   and `r ∣ 2^a + 1` divides `1 + p` for no `p ∈ S` (root has in-degree `0`).
2. Every `q ∈ S` dividing `1 + p` (`p ∈ S`) satisfies `q < p`, so the reachable
   set `T_r = {q ∈ S | reaches r q}` is closed under `S`-children and satisfies
   `∑_{p ∈ T_r} deg_S^+(p) = |T_r| - 1`.
3. Every Mersenne prime in `T_r` has `deg_S^+(q) = 0`, while every non-Mersenne
   leaf of `T_r` shares an odd prime factor with `c` (bounded by core valuations).

Hence bounding the Mersenne leaves of `T_r` is equivalent (both sufficient in
`main` and necessary in `estimates_necessary`, with `ordCompl[2]` eliminated) to:
- `H1`: uniformly bounding the out-degree `deg_S^+(p)` of vertices in `T_r`, and
- `H2`: uniformly bounding the number of branching vertices (`deg_S^+(p) ≥ 2`) in `T_r`.

Credit: @ApolloLaboratory
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R1

open scoped Classical BigOperators

/-- Maximum number of simple children of a single vertex in a seed prime's descendant tree. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ D : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let reaches := Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1 + p)
      ∀ r ∈ S, r ∣ 2 ^ a + 1 → ∀ p ∈ S, reaches r p →
        (S.filter (fun q => q ∣ 1 + p)).card ≤ D

/-- Number of branching vertices (at least two simple children) in a seed prime's descendant tree. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let reaches := Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1 + p)
      ∀ r ∈ S, r ∣ 2 ^ a + 1 →
        (S.filter (fun p => reaches r p ∧ 2 ≤ (S.filter (fun q => q ∣ 1 + p)).card)).card ≤ B

theorem prod_factorization_mem {S : Finset ℕ} (hp : ∀ q ∈ S, q.Prime)
    {q : ℕ} (hq : q ∈ S) :
    (∏ p ∈ S, p).factorization q = 1 := by
  rw [Nat.factorization_prod (fun p h => (hp p h).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p h => by rw [(hp p h).factorization, Finsupp.single_apply])]
  simp [hq]

private theorem supply_one {a c q : ℕ} {S : Finset ℕ}
    (hc : Odd c) (hq : q ∈ S) (hq3 : 3 ≤ q)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p)) :
    (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)).factorization q +
      ∑ p ∈ S, (1 + p).factorization q = 1 := by
  let u := ∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)
  have hu0 : u ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => by positivity
  have hS1 : (∏ p ∈ S, (1 + p)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => by positivity
  have hb0 : 2 * (2 ^ a * c) ≠ 0 := by
    have hc0 : c ≠ 0 := hc.pos.ne'
    positivity
  have hSp : (∏ p ∈ S, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p h => (hp p h).1.ne_zero
  have hqp : q.Prime := (hp q hq).1
  have hnot2b : ¬ q ∣ 2 * (2 ^ a * c) := by
    intro hd
    rcases hqp.dvd_mul.mp hd with hq2 | hqb
    · have := Nat.le_of_dvd (by decide : 0 < 2) hq2
      omega
    · exact (hp q hq).2 hqb
  have hS_fac : (∏ p ∈ S, (1 + p)).factorization q = ∑ p ∈ S, (1 + p).factorization q := by
    rw [Nat.factorization_prod (fun p _ => by positivity), Finsupp.finsetSum_apply]
  have hval := congrArg (fun n : ℕ => n.factorization q) hbal
  change (u * ∏ p ∈ S, (1 + p)).factorization q =
    ((2 * (2 ^ a * c)) * ∏ p ∈ S, p).factorization q at hval
  rw [Nat.factorization_mul hu0 hS1, Finsupp.add_apply, hS_fac,
    Nat.factorization_mul hb0 hSp, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hnot2b, zero_add,
    prod_factorization_mem (fun p h => (hp p h).1) hq] at hval
  exact hval

private theorem child_lt {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp3 : 3 ≤ p) (hq3 : 3 ≤ q) (hd : q ∣ 1 + p) : q < p := by
  have hle : q ≤ 1 + p := Nat.le_of_dvd (by omega) hd
  have ⟨i, hi⟩ := hp.odd_of_ne_two (by omega)
  have ⟨j, hj⟩ := hq.odd_of_ne_two (by omega)
  have hne : q ≠ p := by
    rintro rfl
    exact hp.not_dvd_one ((Nat.dvd_add_iff_left dvd_rfl).mpr hd)
  omega

private theorem tree_edge_sum {a c r : ℕ} {S : Finset ℕ}
    (ha : 5 ≤ a) (hc : Odd c) (hsub : S ⊆ Finset.Icc 3
      (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)))
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p))
    (hr : r ∈ S) (hrd : r ∣ 2 ^ a + 1) :
    let reach := Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1 + p)
    let T := S.filter (fun q => reach r q)
    let ch := fun p : ℕ => S.filter (fun q => q ∣ 1 + p)
    ∑ p ∈ T, (ch p).card = T.card - 1 := by
  intro reach T ch
  have h3 (q : ℕ) (hq : q ∈ S) : 3 ≤ q := (Finset.mem_Icc.mp (hsub hq)).1
  have reach_mem {q : ℕ} (h : reach r q) : q ∈ S := by
    cases h with
    | refl => exact hr
    | tail _ hs => exact hs.1
  have root_no_parent (p : ℕ) (hps : p ∈ S) : ¬ r ∣ 1 + p := by
    intro hd
    have hsup := supply_one hc hr (h3 r hr) hp hbal
    let u := ∏ x ∈ (2 ^ a * c).primeFactors, (1 + x ^ (2 ^ a * c).factorization x)
    have hu_eq : u = (2 ^ a + 1) * (∏ x ∈ c.primeFactors, (1 + x ^ c.factorization x)) :=
      OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3.sigma_power_two_times (by omega) hc
    have hru : r ∣ u := hu_eq ▸ dvd_mul_of_dvd_left hrd _
    have hu0 : u ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x _ => by positivity
    have h1 : 1 ≤ u.factorization r := ((hp r hr).1.dvd_iff_one_le_factorization hu0).mp hru
    have h2 : 1 ≤ (1 + p).factorization r :=
      ((hp r hr).1.dvd_iff_one_le_factorization (by omega)).mp hd
    have hsum : (1 + p).factorization r ≤ ∑ x ∈ S, (1 + x).factorization r :=
      Finset.single_le_sum (f := fun x => (1 + x).factorization r) (fun _ _ => Nat.zero_le _) hps
    change u.factorization r + ∑ x ∈ S, (1 + x).factorization r = 1 at hsup
    omega
  have disj : (↑T : Set ℕ).PairwiseDisjoint ch := by
    intro p₁ hp₁ p₂ hp₂ hne
    change Disjoint (ch p₁) (ch p₂)
    rw [Finset.disjoint_left]
    intro q hq₁ hq₂
    obtain ⟨hqs, hd₁⟩ := Finset.mem_filter.mp hq₁
    obtain ⟨_, hd₂⟩ := Finset.mem_filter.mp hq₂
    have hsup := supply_one hc hqs (h3 q hqs) hp hbal
    have hp₁s : p₁ ∈ S := (Finset.mem_filter.mp hp₁).1
    have hp₂s : p₂ ∈ S := (Finset.mem_filter.mp hp₂).1
    have hv₁ : 1 ≤ (1 + p₁).factorization q :=
      ((hp q hqs).1.dvd_iff_one_le_factorization (by omega)).mp hd₁
    have hv₂ : 1 ≤ (1 + p₂).factorization q :=
      ((hp q hqs).1.dvd_iff_one_le_factorization (by omega)).mp hd₂
    have hsub2 : ({p₁, p₂} : Finset ℕ) ⊆ S := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hp₁s
      · exact (Finset.mem_singleton.mp hx) ▸ hp₂s
    have hpair : ∑ x ∈ ({p₁, p₂} : Finset ℕ), (1 + x).factorization q ≤
        ∑ x ∈ S, (1 + x).factorization q :=
      Finset.sum_le_sum_of_subset hsub2
    rw [Finset.sum_pair hne] at hpair
    omega
  have hbi : T.biUnion ch = T.erase r := by
    ext q
    simp only [Finset.mem_biUnion, Finset.mem_erase]
    constructor
    · rintro ⟨p, hpT, hqc⟩
      obtain ⟨hps, hrp⟩ := Finset.mem_filter.mp hpT
      obtain ⟨hqs, hd⟩ := Finset.mem_filter.mp hqc
      have hne : q ≠ r := by
        rintro rfl
        exact root_no_parent p hps hd
      have hlt : q < p := child_lt (hp p hps).1 (hp q hqs).1 (h3 p hps) (h3 q hqs) hd
      exact ⟨hne, Finset.mem_filter.mpr ⟨hqs, hrp.tail ⟨hqs, hlt, hd⟩⟩⟩
    · rintro ⟨hne, hqT⟩
      obtain ⟨hqs, hrq⟩ := Finset.mem_filter.mp hqT
      cases hrq with
      | refl => exact absurd rfl hne
      | tail hrp hstep =>
        exact ⟨_, Finset.mem_filter.mpr ⟨reach_mem hrp, hrp⟩,
          Finset.mem_filter.mpr ⟨hqs, hstep.2.2⟩⟩
  have hrT : r ∈ T := Finset.mem_filter.mpr ⟨hr, Relation.ReflTransGen.refl⟩
  rw [← Finset.card_biUnion disj, hbi, Finset.card_erase_of_mem hrT]

private theorem mersenne_no_children {S : Finset ℕ}
    (hp : ∀ q ∈ S, q.Prime) (h3 : ∀ q ∈ S, 3 ≤ q)
    {q : ℕ} (hqm : ordCompl[2] (1 + q) = 1) :
    (S.filter (fun x => x ∣ 1 + q)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x hxs hd
  have hnot2 : ¬ 2 ∣ x := by
    intro h2
    have := ((hp x hxs).dvd_iff_eq (by decide : 2 ≠ 1)).mp h2
    have := h3 x hxs
    omega
  have hd_odd : x ∣ ordCompl[2] (1 + q) := Nat.dvd_ordCompl_of_dvd_not_dvd hd hnot2
  rw [hqm] at hd_odd
  exact (hp x hxs).not_dvd_one hd_odd

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3.H2 := by
  intro h₁ h₂ c hc hcf
  obtain ⟨D, hD⟩ := h₁ c hc hcf
  obtain ⟨B, hB⟩ := h₂ c hc hcf
  refine ⟨1 + B * D, ?_⟩
  intro a S b u ha hcard hsub hp hbal reach r hr hrd
  let T := S.filter (fun q => reach r q)
  let M := S.filter (fun q => ordCompl[2] (1 + q) = 1 ∧ reach r q)
  let ch := fun p : ℕ => S.filter (fun q => q ∣ 1 + p)
  let Sp := S.filter (fun p => reach r p ∧ 2 ≤ (ch p).card)
  have h3 (q : ℕ) (hq : q ∈ S) : 3 ≤ q := (Finset.mem_Icc.mp (hsub hq)).1
  have hMT : M ⊆ T := fun q hq =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2.2⟩
  have hrT : r ∈ T := Finset.mem_filter.mpr ⟨hr, Relation.ReflTransGen.refl⟩
  have hTpos : 1 ≤ T.card := Finset.one_le_card.mpr ⟨r, hrT⟩
  have hMT_card : M.card ≤ T.card := Finset.card_le_card hMT
  have hedge : ∑ p ∈ T, (ch p).card = T.card - 1 :=
    tree_edge_sum ha hc hsub hp hbal hr hrd
  have hM0 : ∑ p ∈ M, (ch p).card = 0 :=
    Finset.sum_eq_zero fun q hq =>
      mersenne_no_children (fun x hx => (hp x hx).1) h3 (Finset.mem_filter.mp hq).2.1
  have hsdiff := Finset.sum_sdiff hMT (f := fun p => (ch p).card)
  rw [hM0, add_zero, hedge] at hsdiff
  have hstep : ∑ p ∈ T \ M, (ch p).card ≤
      (T \ M).card + ∑ p ∈ T \ M, ((ch p).card - 1) := by
    calc
      ∑ p ∈ T \ M, (ch p).card ≤ ∑ p ∈ T \ M, (1 + ((ch p).card - 1)) :=
        Finset.sum_le_sum fun p _ => by omega
      _ = (T \ M).card + ∑ p ∈ T \ M, ((ch p).card - 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  have hsdiff_card : (T \ M).card + M.card = T.card := Finset.card_sdiff_add_card_eq_card hMT
  have hsub_sum : ∑ p ∈ T \ M, ((ch p).card - 1) ≤ ∑ p ∈ T, ((ch p).card - 1) :=
    Finset.sum_le_sum_of_subset (Finset.sdiff_subset)
  have hM_le : M.card ≤ 1 + ∑ p ∈ T, ((ch p).card - 1) := by omega
  have hT_to_Sp : ∑ p ∈ T, ((ch p).card - 1) ≤ ∑ p ∈ Sp, D := by
    have hsplit : ∑ p ∈ T, ((ch p).card - 1) = ∑ p ∈ Sp, ((ch p).card - 1) := by
      have hSpT : Sp ⊆ T := fun p hp' =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp').1, (Finset.mem_filter.mp hp').2.1⟩
      have hrest : ∑ p ∈ T \ Sp, ((ch p).card - 1) = 0 := by
        apply Finset.sum_eq_zero
        intro p hp'
        obtain ⟨hpT, hnSp⟩ := Finset.mem_sdiff.mp hp'
        obtain ⟨hps, hrp⟩ := Finset.mem_filter.mp hpT
        have hlt2 : ¬ 2 ≤ (ch p).card := fun h2 =>
          hnSp (Finset.mem_filter.mpr ⟨hps, hrp, h2⟩)
        omega
      have hs := Finset.sum_sdiff hSpT (f := fun p => (ch p).card - 1)
      omega
    rw [hsplit]
    apply Finset.sum_le_sum
    intro p hp'
    obtain ⟨hps, hrp, _⟩ := Finset.mem_filter.mp hp'
    have hleD : (ch p).card ≤ D := hD a S ha hcard hsub hp hbal r hr hrd p hps hrp
    omega
  have hSp_sum : ∑ _p ∈ Sp, D = Sp.card * D := by simp
  have hSp_card : Sp.card ≤ B := hB a S ha hcard hsub hp hbal r hr hrd
  have hBD : Sp.card * D ≤ B * D := Nat.mul_le_mul_right D hSp_card
  change M.card ≤ 1 + B * D
  omega

/-- Both branching estimates follow back from the Mersenne descendant bound. -/
theorem estimates_necessary (h : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3.H2) :
    H1 ∧ H2 := by
  have excess_bound : ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
      ∃ E : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
        let b := 2 ^ a * c
        let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
        5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
        u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
        let reaches := Relation.ReflTransGen (fun p q : ℕ => q ∈ S ∧ q < p ∧ q ∣ 1 + p)
        ∀ r ∈ S, r ∣ 2 ^ a + 1 →
          ∑ p ∈ S.filter (fun q => reaches r q),
            ((S.filter (fun q => q ∣ 1 + p)).card - 1) ≤ E := by
    intro c hc hcf
    obtain ⟨K, hK⟩ := h c hc hcf
    let C₀ := ∑ w ∈ c.primeFactors, (c.factorization w + 1)
    refine ⟨K + C₀, ?_⟩
    intro a S b u ha hcard hsub hp hbal reach r hr hrd
    let T := S.filter (fun q => reach r q)
    let ch := fun p : ℕ => S.filter (fun q => q ∣ 1 + p)
    let L := T.filter (fun q => (ch q).card = 0)
    let M := S.filter (fun q => ordCompl[2] (1 + q) = 1 ∧ reach r q)
    have hLT : L ⊆ T := Finset.filter_subset _ _
    have hrT : r ∈ T := Finset.mem_filter.mpr ⟨hr, Relation.ReflTransGen.refl⟩
    have hTpos : 1 ≤ T.card := Finset.one_le_card.mpr ⟨r, hrT⟩
    have hLT_card : L.card ≤ T.card := Finset.card_le_card hLT
    have hedge : ∑ p ∈ T, (ch p).card = T.card - 1 :=
      tree_edge_sum ha hc hsub hp hbal hr hrd
    have hL0 : ∑ p ∈ L, (ch p).card = 0 :=
      Finset.sum_eq_zero fun q hq => (Finset.mem_filter.mp hq).2
    have hsdiff := Finset.sum_sdiff hLT (f := fun p => (ch p).card)
    rw [hL0, add_zero, hedge] at hsdiff
    have hnonleaf : ∑ p ∈ T \ L, (ch p).card =
        (T \ L).card + ∑ p ∈ T \ L, ((ch p).card - 1) := by
      have h1 : ∀ p ∈ T \ L, (ch p).card = 1 + ((ch p).card - 1) := by
        intro p hp'
        obtain ⟨hpT, hnL⟩ := Finset.mem_sdiff.mp hp'
        have hne0 : (ch p).card ≠ 0 := fun h0 => hnL (Finset.mem_filter.mpr ⟨hpT, h0⟩)
        omega
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    have hL_zero_ex : ∑ p ∈ L, ((ch p).card - 1) = 0 := by
      apply Finset.sum_eq_zero
      intro p hp'
      have h0 := (Finset.mem_filter.mp hp').2
      omega
    have hex_split := Finset.sum_sdiff hLT (f := fun p => (ch p).card - 1)
    rw [hL_zero_ex, add_zero] at hex_split
    have hsdiff_card : (T \ L).card + L.card = T.card := Finset.card_sdiff_add_card_eq_card hLT
    have hex_le_L : ∑ p ∈ T, ((ch p).card - 1) ≤ L.card := by omega
    let d := fun q : ℕ => ordCompl[2] (1 + q)
    have hodd_bal : (∏ q ∈ S, d q) ∣ c * ∏ q ∈ S, q := by
      have hdvd := Finset.prod_dvd_prod_of_dvd (s := S) d (fun q => 1 + q)
        (fun q _ => Nat.ordCompl_dvd (1 + q) 2)
      have hm := hdvd.trans (dvd_mul_left (∏ q ∈ S, (1 + q)) u)
      rw [hbal, show (2 * b) * (∏ q ∈ S, q) = 2 ^ (a + 1) * (c * ∏ q ∈ S, q) by
        dsimp [b]; rw [pow_succ]; ac_rfl] at hm
      have hcop : (∏ q ∈ S, d q).Coprime 2 :=
        Nat.coprime_prod_left_iff.mpr fun q _ =>
          (Nat.prime_two.coprime_iff_not_dvd.mpr
            (Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1 + q ≠ 0))).symm
      exact (hcop.pow_right (a + 1)).dvd_of_dvd_mul_left hm
    have hcover : L ⊆ M ∪ c.primeFactors.biUnion (fun w => S.filter (fun q => w ∣ d q)) := by
      intro q hqL
      obtain ⟨hqT, hch0⟩ := Finset.mem_filter.mp hqL
      obtain ⟨hqs, hrq⟩ := Finset.mem_filter.mp hqT
      by_cases hqm : d q = 1
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqs, hqm, hrq⟩)
      · let w := (d q).minFac
        have hdq_pos : 0 < d q := Nat.ordCompl_pos 2 (by omega : 1 + q ≠ 0)
        have hwp : w.Prime := Nat.minFac_prime hqm
        have hwd : w ∣ d q := Nat.minFac_dvd (d q)
        have hw1q : w ∣ 1 + q := hwd.trans (Nat.ordCompl_dvd (1 + q) 2)
        have hw_prod : w ∣ c * ∏ p ∈ S, p :=
          (hwd.trans (Finset.dvd_prod_of_mem d hqs)).trans hodd_bal
        rcases hwp.dvd_mul.mp hw_prod with hwc | hwS
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨w, Nat.mem_primeFactors.mpr ⟨hwp, hwc, hc.pos.ne'⟩,
              Finset.mem_filter.mpr ⟨hqs, hwd⟩⟩)
        · obtain ⟨p, hps, hwp_dvd⟩ := (hwp.prime.dvd_finsetProd_iff _).mp hwS
          have hweq : p = w := ((hp p hps).1.dvd_iff_eq hwp.ne_one).mp hwp_dvd
          have hmem : p ∈ ch q := Finset.mem_filter.mpr ⟨hps, hweq.symm ▸ hw1q⟩
          have hemp : ch q = ∅ := Finset.card_eq_zero.mp hch0
          rw [hemp] at hmem
          simp at hmem
    have hM_le : M.card ≤ K := hK a S ha hcard hsub hp hbal r hr hrd
    have hbi_le : (c.primeFactors.biUnion (fun w => S.filter (fun q => w ∣ d q))).card ≤ C₀ := by
      calc
        _ ≤ ∑ w ∈ c.primeFactors, (S.filter (fun q => w ∣ d q)).card := Finset.card_biUnion_le
        _ ≤ ∑ w ∈ c.primeFactors, (c.factorization w + 1) := by
          apply Finset.sum_le_sum
          intro w hw
          have hbud := OMA.R_Erdos1052_erdos_1052_R2_H2_R3.demand_budget hc.pos.ne'
            (fun q hq => (hp q hq).1)
            (fun q _ => (Nat.ordCompl_pos 2 (by omega : 1 + q ≠ 0)).ne')
            hodd_bal (Nat.prime_of_mem_primeFactors hw)
          change (S.filter (fun q => w ∣ d q)).card ≤ _ at hbud
          split_ifs at hbud <;> omega
    have hL_card : L.card ≤ K + C₀ := by
      calc
        L.card ≤ (M ∪ c.primeFactors.biUnion (fun w => S.filter (fun q => w ∣ d q))).card :=
          Finset.card_le_card hcover
        _ ≤ M.card + (c.primeFactors.biUnion (fun w => S.filter (fun q => w ∣ d q))).card :=
          Finset.card_union_le _ _
        _ ≤ K + C₀ := Nat.add_le_add hM_le hbi_le
    exact hex_le_L.trans hL_card
  constructor
  · intro c hc hcf
    obtain ⟨E, hE⟩ := excess_bound c hc hcf
    refine ⟨E + 1, ?_⟩
    intro a S b u ha hcard hsub hp hbal reach r hr hrd p hps hrp
    have hex := hE a S ha hcard hsub hp hbal r hr hrd
    change ∑ x ∈ S.filter (fun q => reach r q),
      ((S.filter (fun q => q ∣ 1 + x)).card - 1) ≤ E at hex
    have hpT : p ∈ S.filter (fun q => reach r q) := Finset.mem_filter.mpr ⟨hps, hrp⟩
    have hle := Finset.single_le_sum
      (f := fun x => (S.filter (fun q => q ∣ 1 + x)).card - 1)
      (fun _ _ => Nat.zero_le _) hpT
    omega
  · intro c hc hcf
    obtain ⟨E, hE⟩ := excess_bound c hc hcf
    refine ⟨E, ?_⟩
    intro a S b u ha hcard hsub hp hbal reach r hr hrd
    have hex := hE a S ha hcard hsub hp hbal r hr hrd
    let Sp := S.filter (fun p => reach r p ∧ 2 ≤ (S.filter (fun q => q ∣ 1 + p)).card)
    have hSpT : Sp ⊆ S.filter (fun q => reach r q) := fun p hp' =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp').1, (Finset.mem_filter.mp hp').2.1⟩
    have h1 : Sp.card ≤ ∑ p ∈ Sp, ((S.filter (fun q => q ∣ 1 + p)).card - 1) := by
      calc
        Sp.card = ∑ _p ∈ Sp, 1 := by simp
        _ ≤ ∑ p ∈ Sp, ((S.filter (fun q => q ∣ 1 + p)).card - 1) := by
          apply Finset.sum_le_sum
          intro p hp'
          have h2 := (Finset.mem_filter.mp hp').2.2
          omega
    have h2 : ∑ p ∈ Sp, ((S.filter (fun q => q ∣ 1 + p)).card - 1) ≤
        ∑ p ∈ S.filter (fun q => reach r q), ((S.filter (fun q => q ∣ 1 + p)).card - 1) :=
      Finset.sum_le_sum_of_subset hSpT
    exact h1.trans (h2.trans hex)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H2_R1
