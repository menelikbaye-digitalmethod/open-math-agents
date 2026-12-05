import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R1_H1_R2
import Mathlib

/-!
Step H1 of Erdos1052.erdos_1052.R2.H2.R1.H3.R2.H1.R1.H1.R2: every entrance into `V` needs its own terminal.

No prime of `S` divides `c`, so the divisibility `∏ (1 + p) ∣ 2 ^ (a + 1) c ∏ p` lets each `x ∈ S` divide
`1 + p` for at most one `p ∈ S` (`unique_parent`). Double counting the pairs `x ∣ 1 + p` with `x ∈ V`
gives `#entrances ≤ #terminals`. Terminals split into `o = 1` (in `M`), least odd factor in `S` (where
that factor is injective by `unique_parent`), and least odd factor outside `S`: those factors are odd
primes outside `S` whose product divides `c`, so there are fewer than `c` of them.
-/

open Finset

namespace A6Ent

theorem unique_parent {a c : ℕ} {S : Finset ℕ} (hS : ∀ p∈S, p.Prime ∧ ¬p∣2*(2^a*c))
    (hdiv : (∏p∈S,(1+p)) ∣ (2*(2^a*c)) * (∏p∈S,p)) {x : ℕ} (hx : x ∈ S) :
    (S.filter (fun p => x ∣ 1+p)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro p1 h1 p2 h2
  by_contra hne
  rw [Finset.mem_filter] at h1 h2
  obtain ⟨hxp, hxn⟩ := hS x hx
  have hpair : (1+p1)*(1+p2) ∣ ∏ p∈S, (1+p) := by
    have hsub : ({p1, p2} : Finset ℕ) ⊆ S := by
      intro y hy
      rw [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact h1.1
      · exact h2.1
    have := Finset.prod_dvd_prod_of_subset _ _ (fun p => 1+p) hsub
    rwa [Finset.prod_pair hne] at this
  have hx2 : x * x ∣ (2*(2^a*c)) * (∏p∈S,p) :=
    (mul_dvd_mul h1.2 h2.2).trans (hpair.trans hdiv)
  have hcop : Nat.Coprime x (2*(2^a*c)) := (Nat.Prime.coprime_iff_not_dvd hxp).mpr hxn
  have hx2' : x * x ∣ ∏ p∈S, p := (Nat.Coprime.mul hcop hcop).dvd_of_dvd_mul_left hx2
  rw [← Finset.mul_prod_erase S (fun p => p) hx] at hx2'
  have hx1 : x ∣ ∏ p ∈ S.erase x, p := (mul_dvd_mul_iff_left hxp.ne_zero).mp hx2'
  obtain ⟨y, hy, hxy⟩ := (Prime.dvd_finset_prod_iff hxp.prime _).mp hx1
  have hyp := (hS y (Finset.mem_of_mem_erase hy)).1
  have hxy' : x = y := (Nat.prime_dvd_prime_iff_eq hxp hyp).mp hxy
  exact Finset.ne_of_mem_erase hy hxy'.symm

theorem q_dvd (t : ℕ) : (ordCompl[2] (1+t)).minFac ∣ 1 + t :=
  (Nat.minFac_dvd _).trans (Nat.ordCompl_dvd _ _)

theorem ent : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R1_H1_R2.H1 := by
  intro a c S V hc hVS hS hdiv
  dsimp only
  have huniq := fun x (hx : x ∈ S) => unique_parent hS hdiv hx
  -- step 1: entrances are at most the terminals
  have h1 : ((S \ V).biUnion (fun p => V.filter (fun r => r∣1+p))).card ≤
      ∑ x ∈ V, ((S \ V).filter (fun p => x ∣ 1+p)).card := by
    refine Finset.card_biUnion_le.trans (le_of_eq ?_)
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have h2 : ∀ x ∈ V, ((S \ V).filter (fun p => x ∣ 1+p)).card +
      (V.filter (fun p => x ∣ 1+p)).card ≤ 1 := by
    intro x hx
    rw [← Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter Finset.sdiff_disjoint)]
    refine le_trans (Finset.card_le_card ?_) (huniq x (hVS hx))
    intro p hp
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff] at hp ⊢
    rcases hp with ⟨⟨h, _⟩, hd⟩ | ⟨h, hd⟩
    · exact ⟨h, hd⟩
    · exact ⟨hVS h, hd⟩
  have hswap : ∑ x ∈ V, (V.filter (fun p => x ∣ 1+p)).card =
      ∑ p ∈ V, (V.filter (fun x => x ∣ 1+p)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have h3 : (V.filter (fun p => ¬ ∀ r∈V, ¬r∣1+p)).card ≤
      ∑ p ∈ V, (V.filter (fun x => x ∣ 1+p)).card := by
    calc (V.filter (fun p => ¬ ∀ r∈V, ¬r∣1+p)).card
        = ∑ p ∈ V.filter (fun p => ¬ ∀ r∈V, ¬r∣1+p), 1 := Finset.card_eq_sum_ones _
      _ ≤ ∑ p ∈ V.filter (fun p => ¬ ∀ r∈V, ¬r∣1+p), (V.filter (fun x => x ∣ 1+p)).card := by
        apply Finset.sum_le_sum
        intro p hp
        have h := (Finset.mem_filter.mp hp).2
        simp only [not_forall, not_not, exists_prop] at h
        obtain ⟨r, hr, hrd⟩ := h
        exact Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨hr, hrd⟩⟩
      _ ≤ ∑ p ∈ V, (V.filter (fun x => x ∣ 1+p)).card :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hsplit := Finset.card_filter_add_card_filter_not (s := V)
    (fun p => ∀ r∈V, ¬r∣1+p)
  have hsum2 := Finset.sum_le_sum h2
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hsum2
  set L := V.filter (fun p => ∀ r∈V, ¬r∣1+p) with hL
  have hEL : ((S \ V).biUnion (fun p => V.filter (fun r => r∣1+p))).card ≤ L.card := by
    omega
  -- step 2: split the terminals
  set W := L.filter (fun p => ordCompl[2] (1+p) ≠ 1 ∧ (ordCompl[2] (1+p)).minFac ∈ S) with hW
  set L3 := L.filter (fun p => ordCompl[2] (1+p) ≠ 1 ∧ (ordCompl[2] (1+p)).minFac ∉ S) with hL3
  set M := V.filter (fun p => ordCompl[2] (1+p) = 1) with hM
  have hLsplit : L.card ≤ M.card + W.card + L3.card := by
    have hsub : L ⊆ (M ∪ W) ∪ L3 := by
      intro p hp
      simp only [Finset.mem_union, hM, hW, hL3, Finset.mem_filter]
      have hpV : p ∈ V := (Finset.mem_filter.mp hp).1
      by_cases ho : ordCompl[2] (1+p) = 1
      · exact Or.inl (Or.inl ⟨hpV, ho⟩)
      · by_cases hq : (ordCompl[2] (1+p)).minFac ∈ S
        · exact Or.inl (Or.inr ⟨hp, ho, hq⟩)
        · exact Or.inr ⟨hp, ho, hq⟩
    refine (Finset.card_le_card hsub).trans ?_
    refine (Finset.card_union_le _ _).trans ?_
    have := Finset.card_union_le M W
    omega
  -- step 3: the least odd factor is injective on W
  have hWimg : (W.image (fun p => (ordCompl[2] (1+p)).minFac)).card = W.card := by
    apply Finset.card_image_of_injOn
    intro t1 ht1 t2 ht2 heq
    have ht1' := Finset.mem_filter.mp (Finset.mem_coe.mp ht1)
    have ht2' := Finset.mem_filter.mp (Finset.mem_coe.mp ht2)
    have hyS := ht1'.2.2
    have hL1 := (Finset.mem_filter.mp ht1'.1).1
    have hL2 := (Finset.mem_filter.mp ht2'.1).1
    have hu := Finset.card_le_one.mp (huniq _ hyS)
    apply hu
    · exact Finset.mem_filter.mpr ⟨hVS hL1, q_dvd t1⟩
    · refine Finset.mem_filter.mpr ⟨hVS hL2, ?_⟩
      have := q_dvd t2
      simp only at heq
      rw [heq]
      exact this
  -- step 4: terminals whose least odd factor lies outside S are paid by c
  have hL3c : L3.card ≤ c := by
    have hprime : ∀ t ∈ L3, (ordCompl[2] (1+t)).minFac.Prime := by
      intro t ht
      exact Nat.minFac_prime (Finset.mem_filter.mp ht).2.1
    have hdvd1 : (∏ t ∈ L3, (ordCompl[2] (1+t)).minFac) ∣ (2*(2^a*c)) * (∏p∈S,p) := by
      refine (Finset.prod_dvd_prod_of_dvd _ _ (fun t _ => q_dvd t)).trans ?_
      refine (Finset.prod_dvd_prod_of_subset _ _ (fun p => 1+p) ?_).trans hdiv
      intro t ht
      exact hVS (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
    have hcop : Nat.Coprime (∏ t ∈ L3, (ordCompl[2] (1+t)).minFac) (2*2^a*(∏p∈S,p)) := by
      apply Nat.Coprime.prod_left
      intro t ht
      have hqp := hprime t ht
      apply (Nat.Prime.coprime_iff_not_dvd hqp).mpr
      intro hd
      have hnS := (Finset.mem_filter.mp ht).2.2
      have hodd : ¬ 2 ∣ (ordCompl[2] (1+t)).minFac := by
        intro h2
        have h2' := h2.trans (Nat.minFac_dvd (ordCompl[2] (1+t)))
        exact Nat.not_dvd_ordCompl Nat.prime_two (by omega) h2'
      rcases (Nat.Prime.dvd_mul hqp).mp hd with hd | hd
      · rcases (Nat.Prime.dvd_mul hqp).mp hd with hd | hd
        · have h2eq := (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp hd
          exact hodd ⟨1, by rw [h2eq]⟩
        · have h2eq := (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp (hqp.dvd_of_dvd_pow hd)
          exact hodd ⟨1, by rw [h2eq]⟩
      · obtain ⟨y, hy, hxy⟩ := (Prime.dvd_finset_prod_iff hqp.prime _).mp hd
        have := (Nat.prime_dvd_prime_iff_eq hqp (hS y hy).1).mp hxy
        exact hnS (this ▸ hy)
    have hdvd2 : (∏ t ∈ L3, (ordCompl[2] (1+t)).minFac) ∣ c * (2*2^a*(∏p∈S,p)) := by
      have e : (2*(2^a*c)) * (∏p∈S,p) = c * (2*2^a*(∏p∈S,p)) := by ring
      rw [← e]
      exact hdvd1
    have hdvd3 := hcop.dvd_of_dvd_mul_right hdvd2
    have hle := Nat.le_of_dvd hc hdvd3
    have hpow : 2 ^ L3.card ≤ ∏ t ∈ L3, (ordCompl[2] (1+t)).minFac :=
      Finset.pow_card_le_prod _ _ _ (fun t ht => (hprime t ht).two_le)
    have hlt := Nat.lt_two_pow_self (n := L3.card)
    omega
  rw [hWimg]
  omega

end A6Ent

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R1_H1_R2.H1 := A6Ent.ent
