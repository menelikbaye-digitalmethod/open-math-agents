import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3

/-!
Repeated odd primes with only simple, single-odd-factor suppliers force a pair
of shifted prime divisors on the same power-of-four orbit. Modulo three the
exponents of two in the two shifts have the same parity. The upper shift is
divisible by eight; projecting upper sources to odd parts bounds the number
of distinct targets. The two hypotheses isolate this orbit count and the
remaining support fed by binary, nonlinear, or mixed suppliers.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R3.H1.R3 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R3.H1
-- Credit: @sarrazola

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R3

open Classical

/-- Count odd repeated targets receiving any non-pure contribution. -/
def H1 : Prop :=
  ∀ q : ℕ, ∃ B : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 3 ∈ S → q ∈ S → q ≠ 3 →
    (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ),
      n.factorization 3 % (2 * d) = d) →
    (S.filter (fun r => 3 < r ∧ (∃ p ∈ n.primeFactors, r ∣ 1+p^n.factorization p ∧ ¬(p ≠ 2 ∧ n.factorization p = 1 ∧ ∃ a : ℕ, p+1 = 2^a*r)))).card ≤ B

def H2 : Prop :=
  ∀ q : ℕ, ∃ B : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 3 ∈ S → q ∈ S → q ≠ 3 →
    (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ),
      n.factorization 3 % (2 * d) = d) →
    (n.primeFactors.erase 2).card + 2*q + 1 < n.factorization 2 + 1 →
    (n.primeFactors.filter (fun r => 3 < r ∧ (∃ s ∈ n.primeFactors, ∃ t ∈ n.primeFactors, s < t ∧
      n.factorization s = 1 ∧ n.factorization t = 1 ∧ 8 ∣ t+1 ∧
      ∃ a k : ℕ, s+1 = 2^a*r ∧ t+1 = 4^(k+1)*(s+1)))).card ≤ B

-- The product-square and unitary balance equivalences are from cbastean's
-- merged reduction #47405. The event accepts only the parent module as import.
open Finset

/-- A repeated prime in a product comes from a single square or a collision of two sources. -/
theorem square_dvd_prod_iff {ι : Type*} [DecidableEq ι] (T : Finset ι) (f : ι → ℕ)
    {p : ℕ} (hp : p.Prime) :
    p^2 ∣ ∏ r ∈ T, f r ↔
    (∃ r ∈ T, p^2 ∣ f r) ∨
    (∃ r ∈ T, ∃ s ∈ T, r ≠ s ∧ p ∣ Nat.gcd (f r) (f s)) := by
  classical
  constructor
  · induction T using Finset.induction_on with
    | empty =>
      intro h
      simp only [prod_empty] at h
      exact False.elim (hp.not_dvd_one ((dvd_pow_self p (by decide : 2 ≠ 0)).trans h))
    | @insert r T hr ih =>
      rw [prod_insert hr]
      intro h
      by_cases hx : p ∣ f r
      · by_cases hy : p ∣ ∏ s ∈ T, f s
        · obtain ⟨s, hs, hys⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hy
          exact Or.inr ⟨r, mem_insert_self _ _, s, mem_insert_of_mem hs,
            (by rintro rfl; exact hr hs), Nat.dvd_gcd hx hys⟩
        · exact Or.inl ⟨r, mem_insert_self _ _,
            ((hp.coprime_iff_not_dvd.mpr hy).pow_left 2).dvd_of_dvd_mul_right h⟩
      · have hrest := ((hp.coprime_iff_not_dvd.mpr hx).pow_left 2).dvd_of_dvd_mul_left h
        rcases ih hrest with ⟨s,hs,hd⟩ | ⟨s,hs,t,ht,hst,hd⟩
        · exact Or.inl ⟨s,mem_insert_of_mem hs,hd⟩
        · exact Or.inr ⟨s,mem_insert_of_mem hs,t,mem_insert_of_mem ht,hst,hd⟩
  · rintro (⟨r,hr,hd⟩ | ⟨r,hr,s,hs,hrs,hd⟩)
    · exact hd.trans (Finset.dvd_prod_of_mem f hr)
    · rw [← Finset.mul_prod_erase T f hr, pow_two]
      exact Nat.mul_dvd_mul (hd.trans (Nat.gcd_dvd_left _ _))
        ((hd.trans (Nat.gcd_dvd_right _ _)).trans (Finset.dvd_prod_of_mem f (mem_erase.mpr ⟨hrs.symm,hs⟩)))

/-- Away from two, unitary balance identifies the repeated support exactly. -/
theorem repeated_iff {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp : p.Prime) (h2 : p ≠ 2) :
    p^2 ∣ n ↔ (∃ r ∈ n.primeFactors, p^2 ∣ 1+r^n.factorization r) ∨
      (∃ r ∈ n.primeFactors, ∃ s ∈ n.primeFactors, r ≠ s ∧
        p ∣ Nat.gcd (1+r^n.factorization r) (1+s^n.factorization s)) := by
  rw [← square_dvd_prod_iff n.primeFactors (fun r => 1+r^n.factorization r) hp,
    OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
  refine ⟨fun h => h.trans (dvd_mul_left _ _), ?_⟩
  exact ((hp.coprime_iff_not_dvd.mpr (fun h => h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))).pow_left 2).dvd_of_dvd_mul_left

private theorem binary_mod_three (a : ℕ) :
    2^a % 3 = if a%2=0 then 1 else 2 := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [pow_succ]
    split_ifs at * <;> omega

private theorem source_residue {p r a : ℕ} (hp : p.Prime) (hr : r.Prime)
    (h3 : 3 < r) (he : p+1 = 2^a*r) :
    (a%2 = 0 ∧ r%3 = 2) ∨ (a%2 = 1 ∧ r%3 = 1) := by
  have hr0 : r%3 ≠ 0 := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hr).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have hl : r ≤ p+1 := by
    rw [he]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hp0 : p%3 ≠ 0 := by
    intro h
    have e := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp (Nat.dvd_of_mod_eq_zero h)
    have : r ≠ 4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) hr
    omega
  have hm : (p+1)%3 = ((2^a%3)*(r%3))%3 := he ▸ Nat.mul_mod _ _ _
  rw [binary_mod_three] at hm
  split_ifs at hm <;> omega

private theorem no_square_pure {n r p : ℕ} (hr : r.Prime) (h3 : 3 < r)
    (hp : (p ≠ 2 ∧ n.factorization p = 1 ∧ ∃ a : ℕ, p+1 = 2^a*r)) : ¬r^2 ∣ 1+p^n.factorization p := by
  obtain ⟨_, he, a, ha⟩ := hp
  rw [he, pow_one, Nat.add_comm, ha, pow_two]
  intro hd
  have hd2 : r ∣ 2^a := Nat.dvd_of_mul_dvd_mul_right hr.pos hd
  have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow hd2)
  omega

private theorem orbit_of_lt {n r s t : ℕ} (hr : r.Prime) (h3 : 3 < r)
    (hs : s ∈ n.primeFactors) (ht : t ∈ n.primeFactors) (hst : s < t)
    (ps : (s ≠ 2 ∧ n.factorization s = 1 ∧ ∃ a : ℕ, s+1 = 2^a*r)) (pt : (t ≠ 2 ∧ n.factorization t = 1 ∧ ∃ a : ℕ, t+1 = 2^a*r)) : (∃ s ∈ n.primeFactors, ∃ t ∈ n.primeFactors, s < t ∧
      n.factorization s = 1 ∧ n.factorization t = 1 ∧ 8 ∣ t+1 ∧
      ∃ a k : ℕ, s+1 = 2^a*r ∧ t+1 = 4^(k+1)*(s+1)) := by
  obtain ⟨hs2, es, a, ea⟩ := ps
  obtain ⟨_, et, b, eb⟩ := pt
  have sp := Nat.prime_of_mem_primeFactors hs
  have tp := Nat.prime_of_mem_primeFactors ht
  have ha : a ≠ 0 := by
    rintro rfl
    simp only [pow_zero, one_mul] at ea
    have os := Nat.odd_iff.mp (sp.odd_of_ne_two hs2)
    have orr := Nat.odd_iff.mp (hr.odd_of_ne_two (by omega))
    omega
  have hab : a < b := by
    by_contra! h
    have := Nat.mul_le_mul_right r (Nat.pow_le_pow_right (by decide : 0 < 2) h)
    omega
  have aps := source_residue sp hr h3 ea
  have bpt := source_residue tp hr h3 eb
  have eq : b = 2*((b-a)/2-1+1)+a := by omega
  have three : 3 ≤ b := by omega
  have eight : 8 ∣ t+1 := by
    rw [eb]
    exact (show 2^3 ∣ 2^b from pow_dvd_pow 2 three).trans (dvd_mul_right _ _)
  refine ⟨s,hs,t,ht,hst,es,et,eight,a,(b-a)/2-1,ea,?_⟩
  calc t+1 = 2^b*r := eb
       _ = 4^((b-a)/2-1+1)*(s+1) := by
         conv_lhs => rw [eq]
         rw [pow_add, pow_mul, ea]
         ring

/-- Above three, all repeated primes with only pure suppliers must occur in
a pair of shifted simple primes at a factor of four or more. -/
theorem repeated_cover {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : r.Prime) (h3 : 3 < r) (hd : r^2 ∣ n) : (∃ p ∈ n.primeFactors, r ∣ 1+p^n.factorization p ∧ ¬(p ≠ 2 ∧ n.factorization p = 1 ∧ ∃ a : ℕ, p+1 = 2^a*r)) ∨ (∃ s ∈ n.primeFactors, ∃ t ∈ n.primeFactors, s < t ∧
      n.factorization s = 1 ∧ n.factorization t = 1 ∧ 8 ∣ t+1 ∧
      ∃ a k : ℕ, s+1 = 2^a*r ∧ t+1 = 4^(k+1)*(s+1)) := by
  classical
  by_cases hi : (∃ p ∈ n.primeFactors, r ∣ 1+p^n.factorization p ∧ ¬(p ≠ 2 ∧ n.factorization p = 1 ∧ ∃ a : ℕ, p+1 = 2^a*r))
  · exact Or.inl hi
  right
  have allPure (p : ℕ) (hp : p ∈ n.primeFactors) (h : r ∣ 1+p^n.factorization p) :
      (p ≠ 2 ∧ n.factorization p = 1 ∧ ∃ a : ℕ, p+1 = 2^a*r) := by
    by_contra bad
    exact hi ⟨p,hp,h,bad⟩
  rcases (repeated_iff hn hr (by omega)).mp hd with ⟨p,hp,h⟩ | ⟨s,hs,t,ht,hne,h⟩
  · exact (no_square_pure hr h3 (allPure p hp ((dvd_pow_self r (by decide : 2 ≠ 0)).trans h)) h).elim
  · have ps := allPure s hs (h.trans (Nat.gcd_dvd_left _ _))
    have pt := allPure t ht (h.trans (Nat.gcd_dvd_right _ _))
    rcases lt_or_gt_of_ne hne with hst | hts
    · exact orbit_of_lt hr h3 hs ht hst ps pt
    · exact orbit_of_lt hr h3 ht hs hts pt ps

/-- Every arithmetic orbit in the second bound really is a repeated target.
Thus this bound counts exactly the prime cores represented by such pairs. -/
theorem orbit_forces_square {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : r.Prime) (h3 : 3 < r) (pair : (∃ s ∈ n.primeFactors, ∃ t ∈ n.primeFactors, s < t ∧
      n.factorization s = 1 ∧ n.factorization t = 1 ∧ 8 ∣ t+1 ∧
      ∃ a k : ℕ, s+1 = 2^a*r ∧ t+1 = 4^(k+1)*(s+1))) : r^2 ∣ n := by
  obtain ⟨s,hs,t,ht,hst,es,et,_,a,k,ea,ek⟩ := pair
  have hds : r ∣ s+1 := ea ▸ dvd_mul_left _ _
  have hdt : r ∣ t+1 := ek ▸ hds.trans (dvd_mul_left _ _)
  apply (repeated_iff hn hr (by omega)).mpr
  refine Or.inr ⟨s,hs,t,ht,hst.ne,Nat.dvd_gcd ?_ ?_⟩
  · simpa [es, Nat.add_comm] using hds
  · simpa [et, Nat.add_comm] using hdt

private theorem odd_core {r a x : ℕ} (hr : r.Prime) (h3 : 3 < r)
    (he : x = 2^a*r) : x / 2^(x.factorization 2) = r := by
  rw [he]
  have hnr : ¬2 ∣ r := fun d => (by omega : 2 ≠ r) ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp d)
  rw [Nat.factorization_mul (by positivity) hr.ne_zero, Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hnr, add_zero]
  exact Nat.mul_div_cancel_left _ (by positivity)

/-- One high-valuation upper source per distinct collision target suffices,
regardless of how many pure sources or targets appear below that source. -/
theorem orbit_count (n : ℕ) :
    (n.primeFactors.filter (fun r => 3 < r ∧ (∃ s ∈ n.primeFactors, ∃ t ∈ n.primeFactors, s < t ∧
      n.factorization s = 1 ∧ n.factorization t = 1 ∧ 8 ∣ t+1 ∧
      ∃ a k : ℕ, s+1 = 2^a*r ∧ t+1 = 4^(k+1)*(s+1)))).card ≤
      (n.primeFactors.filter (fun t => n.factorization t = 1 ∧ 8 ∣ t+1)).card := by
  classical
  let T := n.primeFactors.filter (fun t => n.factorization t = 1 ∧ 8 ∣ t+1)
  suffices sub : (n.primeFactors.filter (fun r => 3 < r ∧ (∃ s ∈ n.primeFactors, ∃ t ∈ n.primeFactors, s < t ∧
      n.factorization s = 1 ∧ n.factorization t = 1 ∧ 8 ∣ t+1 ∧
      ∃ a k : ℕ, s+1 = 2^a*r ∧ t+1 = 4^(k+1)*(s+1)))) ⊆
      T.image (fun t => (t+1) / 2^((t+1).factorization 2)) from
    (Finset.card_le_card sub).trans Finset.card_image_le
  intro r hm
  obtain ⟨hr0,h3,s,hs,t,ht,hst,es,et,h8,a,k,ea,ek⟩ := Finset.mem_filter.mp hm
  refine Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨ht,et,h8⟩, ?_⟩
  apply odd_core (Nat.prime_of_mem_primeFactors hr0) h3 (a := 2*(k+1)+a)
  rw [ek, ea, pow_add 2 (2*(k+1)) a, pow_mul 2 2 (k+1)]
  ring

/-- Each orbit consumes two units beyond the one compulsory factor of two
for each odd component. Different targets are charged to different sources. -/
theorem orbit_budget {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (n.primeFactors.erase 2).card +
      2 * (n.primeFactors.filter (fun r => 3 < r ∧ (∃ s ∈ n.primeFactors, ∃ t ∈ n.primeFactors, s < t ∧
      n.factorization s = 1 ∧ n.factorization t = 1 ∧ 8 ∣ t+1 ∧
      ∃ a k : ℕ, s+1 = 2^a*r ∧ t+1 = 4^(k+1)*(s+1)))).card ≤
    n.factorization 2 + 1 := by
  classical
  let P := n.primeFactors.erase 2
  let E (t : ℕ) := n.factorization t = 1 ∧ 8 ∣ t+1
  let F (p : ℕ) := (1+p^n.factorization p).factorization 2
  have hs : (n.primeFactors.filter E) = P.filter E := by
    ext t
    simp only [P, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hm,he⟩
      have ne : t ≠ 2 := by
        rintro rfl
        exact (by decide : ¬8 ∣ 2+1) he.2
      exact ⟨⟨ne,hm⟩,he⟩
    · rintro ⟨⟨_,hm⟩,he⟩
      exact ⟨hm,he⟩
  have localBound (p : ℕ) (hm : p ∈ P) :
      1 + (if E p then 2 else 0) ≤ F p := by
    have hp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hm)
    have nz : 1+p^n.factorization p ≠ 0 := by omega
    split_ifs with he
    · apply (Nat.prime_two.pow_dvd_iff_le_factorization nz).mp
      simpa [he.1, Nat.add_comm] using he.2
    · apply (Nat.prime_two.pow_dvd_iff_le_factorization nz).mp
      change 2^1 ∣ 1+p^n.factorization p
      rw [pow_one, Nat.add_comm, ← even_iff_two_dvd]
      exact (hp.odd_of_ne_two (Finset.ne_of_mem_erase hm)).pow.add_one
  have htotal : (∑ p ∈ n.primeFactors, F p) = n.factorization 2 + 1 := by
    have h := congrArg (fun x : ℕ => x.factorization 2)
      (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn)
    rw [Nat.factorization_prod (fun p _ => by omega), Finsupp.finsetSum_apply,
      Nat.factorization_mul (by decide : (2:ℕ) ≠ 0) hn.2.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_self, Nat.add_comm] at h
    exact h
  have hc := orbit_count n
  change _ ≤ (n.primeFactors.filter E).card at hc
  rw [hs] at hc
  calc P.card + 2 * _ ≤ P.card + 2 * (P.filter E).card := by omega
       _ = ∑ p ∈ P, (1 + if E p then 2 else 0) := by
         rw [Finset.sum_add_distrib, Finset.sum_ite]
         simp [Nat.mul_comm]
       _ ≤ ∑ p ∈ P, F p := Finset.sum_le_sum localBound
       _ ≤ ∑ p ∈ n.primeFactors, F p :=
         Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset ..) (by intros; omega)
       _ = _ := htotal

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3.H1 := by
  classical
  intro h₁ h₂ q
  obtain ⟨B₁,b₁⟩ := h₁ q
  obtain ⟨B₂,b₂⟩ := h₂ q
  refine ⟨4+B₁+max q B₂, ?_⟩
  intro n hn S hS hthree hq hq3 htable
  have i := b₁ n hn S hS hthree hq hq3 htable
  let I := S.filter (fun r => 3 < r ∧ (∃ p ∈ n.primeFactors, r ∣ 1+p^n.factorization p ∧ ¬(p ≠ 2 ∧ n.factorization p = 1 ∧ ∃ a : ℕ, p+1 = 2^a*r)))
  let J := n.primeFactors.filter (fun r => 3 < r ∧ (∃ s ∈ n.primeFactors, ∃ t ∈ n.primeFactors, s < t ∧
      n.factorization s = 1 ∧ n.factorization t = 1 ∧ 8 ∣ t+1 ∧
      ∃ a k : ℕ, s+1 = 2^a*r ∧ t+1 = 4^(k+1)*(s+1)))
  change I.card ≤ B₁ at i
  have j : J.card ≤ max q B₂ := by
    by_cases h : (n.primeFactors.erase 2).card+2*q+1 < n.factorization 2+1
    · exact (b₂ n hn S hS hthree hq hq3 htable h).trans (le_max_right _ _)
    · have hb := orbit_budget hn
      change (n.primeFactors.erase 2).card+2*J.card ≤ n.factorization 2+1 at hb
      exact (show J.card ≤ q by omega).trans (le_max_left _ _)
  have sub : S ⊆ (Finset.range 4 ∪ I) ∪ J := by
    intro r hs
    obtain ⟨hr,_,hd⟩ := (hS r).mp hs
    by_cases h3 : 3 < r
    · have hm := Nat.mem_primeFactors.mpr ⟨hr, (dvd_pow_self r (by decide : 2 ≠ 0)).trans hd, hn.2.ne'⟩
      rcases repeated_cover hn hr h3 hd with h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hs,h3,h⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm,h3,h⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_range.mpr (by omega)))
  calc S.card ≤ _ := Finset.card_le_card sub
       _ ≤ _ := Finset.card_union_le _ _
       _ ≤ (Finset.range 4).card+I.card+J.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
       _ ≤ _ := by simp only [Finset.card_range]; omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R3
