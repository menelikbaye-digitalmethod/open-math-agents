import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1

/-!
A smaller child of a branching prime is a simple prime r with another, larger
simple sibling. The exact balance gives every simple child at most one parent.
At any chosen finite cutoff, only a bounded number of simple primes can have
an odd prime below that cutoff dividing their own successor r+1. The bound is
an explicit sum of valuations of the fixed core, independent of a and S.
After this sieve two different estimates suffice. One concerns smaller
Mersenne children. The other concerns two successive shifts in which every
odd prime divisor of the smaller child's successor lies in S above a chosen
threshold. The latter shift then reaches at least one actual grandchild.
The one-parent observation and the nonmaximum-child count were used in PRs
40502 and 41362. The second-shift valuation sieve is applied to the children.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3

open scoped Classical

/-- Bound smaller fork children whose successor is a power of two. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1+p)) = (2*b) * (∏ p ∈ S, p) →
      (S.filter (fun r =>
        (∃ p ∈ S, r ∣ 1+p ∧ ∃ s ∈ S, r < s ∧ s ∣ 1+p) ∧
        ordCompl[2] (1+r) = 1)).card ≤ K

/-- Bound forks with an actual second shift supported entirely above some cutoff. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ T K : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1+p)) = (2*b) * (∏ p ∈ S, p) →
      (S.filter (fun r =>
        (∃ p ∈ S, r ∣ 1+p ∧ ∃ s ∈ S, r < s ∧ s ∣ 1+p) ∧
        (∃ g ∈ S, g ∣ 1+r) ∧
        ∀ g : ℕ, g.Prime → g ≠ 2 → g ∣ 1+r → T < g ∧ g ∈ S)).card ≤ K

/-- The valuation of a product of distinct primes. -/
theorem support_val {S : Finset ℕ} (hp : ∀ r ∈ S, r.Prime) (g : ℕ) :
    (∏ r ∈ S, r).factorization g = if g ∈ S then 1 else 0 := by
  classical
  rw [Nat.factorization_prod (fun r hr => (hp r hr).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun r hr => by rw [(hp r hr).factorization, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S g _

/-- Each odd prime pays once for every simple prime whose successor it divides. -/
private theorem shift_budget {c a : ℕ} {S : Finset ℕ} (hc : 0 < c)
    (hp : ∀ r ∈ S, r.Prime)
    (hbal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ p ∈ S, (1+p)) = (2*(2^a*c))*(∏ p ∈ S, p))
    {g : ℕ} (hg : g.Prime) (h2 : g ≠ 2) :
    (S.filter (fun r => g ∣ 1+r)).card ≤ c.factorization g + (if g ∈ S then 1 else 0) := by
  classical
  have hn : ∀ p : ℕ, 1+p ≠ 0 := by omega
  have hprod : (∏ p ∈ S, (1+p)) ∣ (2*(2^a*c))*(∏ p ∈ S, p) := by
    rw [← hbal]
    exact dvd_mul_left _ _
  have hpos : 0 < ∏ r ∈ S, r := Finset.prod_pos (fun r h => (hp r h).pos)
  have hd := (Nat.factorization_le_iff_dvd
    (Finset.prod_ne_zero_iff.mpr (fun r _ => hn r)) (by positivity)).2 hprod g
  rw [Nat.factorization_prod (fun r _ => hn r), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by positivity) hpos.ne', Finsupp.add_apply,
    Nat.factorization_mul (by decide : 2 ≠ 0) (by positivity), Finsupp.add_apply,
    Nat.factorization_mul (by positivity) hc.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_pow, Nat.prime_two.factorization,
    Finsupp.single_eq_of_ne h2, Finsupp.single_eq_of_ne h2, support_val hp] at hd
  simp only [zero_add] at hd
  refine (show (S.filter (fun r => g ∣ 1+r)).card ≤ ∑ r ∈ S, (1+r).factorization g from ?_).trans hd
  rw [Finset.card_filter]
  apply Finset.sum_le_sum
  intro r hr
  split_ifs with h
  · exact hg.factorization_pos_of_dvd (hn r) h
  · exact Nat.zero_le _

/-- Every odd divisor of a simple shift comes from the core or the simple support. -/
private theorem shift_prime_support {c a r g : ℕ} {S : Finset ℕ}
    (hp : ∀ q ∈ S, q.Prime)
    (hbal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ p ∈ S, (1+p)) = (2*(2^a*c))*(∏ p ∈ S, p))
    (hr : r ∈ S) (hg : g.Prime) (h2 : g ≠ 2) (hd : g ∣ 1+r) : g ∣ c ∨ g ∈ S := by
  have h := hd.trans (Finset.dvd_prod_of_mem (fun p : ℕ => 1+p) hr)
  have h' := dvd_mul_of_dvd_right h (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p))
  rw [hbal] at h'
  have ng : ¬ g ∣ 2 := fun d => h2 ((Nat.prime_dvd_prime_iff_eq hg Nat.prime_two).mp d)
  rcases hg.dvd_mul.mp h' with hleft | hright
  · exact Or.inl ((hg.dvd_mul.mp ((hg.dvd_mul.mp hleft).resolve_left ng)).resolve_left
      (fun h => ng (hg.dvd_of_dvd_pow h)))
  · obtain ⟨x,hx,hgx⟩ := (hg.prime.dvd_finsetProd_iff _).mp hright
    exact Or.inr (((Nat.prime_dvd_prime_iff_eq hg (hp x hx)).mp hgx).symm ▸ hx)

private theorem children_except_last (D : Finset ℕ) :
    (D.filter (fun r => ∃ t ∈ D, r < t)).card = D.card - 1 := by
  by_cases h : D.Nonempty
  · have sets : D.filter (fun r => ∃ t ∈ D, r < t) = D.erase (D.max' h) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hr,t,ht,hlt⟩
        exact ⟨(hlt.trans_le (D.le_max' t ht)).ne,hr⟩
      · rintro ⟨ne,hr⟩
        exact ⟨hr,D.max' h,D.max'_mem h,lt_of_le_of_ne (D.le_max' r hr) ne⟩
    rw [sets,Finset.card_erase_of_mem (D.max'_mem h)]
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.H2 := by
  classical
  intro first second c hc powerful
  obtain ⟨K,hK⟩ := first c hc powerful
  obtain ⟨T,J,hJ⟩ := second c hc powerful
  let C := max c T
  let error := ∑ g ∈ Finset.range (C+1), (c.factorization g+1)
  refine ⟨K+J+error,?_⟩
  intro a S
  dsimp only
  intro ha hs hI hp hb
  have primeS : ∀ p ∈ S, p.Prime := fun p h => (hp p h).1
  let D := fun p : ℕ => S.filter (fun r => r ∣ 1+p)
  let F := fun p : ℕ => (D p).filter (fun r => ∃ s ∈ D p, r < s)
  let branch := fun r : ℕ => ∃ p ∈ S, r ∣ 1+p ∧ ∃ s ∈ S, r < s ∧ s ∣ 1+p
  let M := S.filter (fun r => branch r ∧ ordCompl[2] (1+r)=1)
  let G := S.filter (fun r => branch r ∧ (∃ g ∈ S, g ∣ 1+r) ∧
      ∀ g : ℕ, g.Prime → g ≠ 2 → g ∣ 1+r → T < g ∧ g ∈ S)
  let A := fun g : ℕ => S.filter (fun r => g.Prime ∧ g ≠ 2 ∧ g ∣ 1+r)
  let U := (Finset.range (C+1)).biUnion A
  have hm : M.card ≤ K := hK a S ha hs hI hp hb
  have hg : G.card ≤ J := hJ a S ha hs hI hp hb
  have hu : U.card ≤ error := by
    change ((Finset.range (C+1)).biUnion A).card ≤ ∑ g ∈ Finset.range (C+1), (c.factorization g+1)
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum ?_)
    intro g _
    by_cases h : g.Prime ∧ g ≠ 2
    · have eq : A g = S.filter (fun r => g ∣ 1+r) := by ext r; simp [A,h.1,h.2]
      rw [eq]
      have hd := shift_budget hc.pos primeS hb h.1 h.2
      split_ifs at hd <;> omega
    · have eq : A g = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro r hr
        exact h ⟨(Finset.mem_filter.mp hr).2.1,(Finset.mem_filter.mp hr).2.2.1⟩
      simp [eq]
  have unique (r : ℕ) (hr : r ∈ S) : (S.filter (fun p => r ∣ 1+p)).card ≤ 1 := by
    have no : ¬ r ∣ c := fun h => (hp r hr).2 (dvd_mul_of_dvd_right h _)
    have two : r ≠ 2 := by have := (Finset.mem_Icc.mp (hI hr)).1; omega
    have v := shift_budget hc.pos primeS hb (primeS r hr) two
    simpa [Nat.factorization_eq_zero_of_not_dvd no,hr] using v
  have disj : (S : Set ℕ).PairwiseDisjoint F := by
    intro p hpS q hqS ne
    apply Finset.disjoint_left.mpr
    intro r hr hq
    have hpa := Finset.mem_filter.mp (Finset.mem_filter.mp hr).1
    have hqa := Finset.mem_filter.mp (Finset.mem_filter.mp hq).1
    apply ne
    exact (Finset.card_le_one.mp (unique r hpa.1)) p (Finset.mem_filter.mpr ⟨hpS,hpa.2⟩)
      q (Finset.mem_filter.mpr ⟨hqS,hqa.2⟩)
  have cover : S.biUnion F ⊆ (M ∪ G) ∪ U := by
    intro r hr
    obtain ⟨p,hpS,hrp⟩ := Finset.mem_biUnion.mp hr
    obtain ⟨hdr,s,hds,hrs⟩ := Finset.mem_filter.mp hrp
    obtain ⟨hrS,hdiv⟩ := Finset.mem_filter.mp hdr
    obtain ⟨hsS,hsdiv⟩ := Finset.mem_filter.mp hds
    have hfork : branch r := ⟨p,hpS,hdiv,s,hsS,hrs,hsdiv⟩
    by_cases hU : r ∈ U
    · exact Finset.mem_union_right _ hU
    apply Finset.mem_union_left
    by_cases hM : ordCompl[2] (1+r) = 1
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hrS,hfork,hM⟩)
    apply Finset.mem_union_right
    have large (g : ℕ) (hg : g.Prime) (h2 : g ≠ 2) (hd : g ∣ 1+r) : C < g := by
      by_contra! h
      exact hU (Finset.mem_biUnion.mpr
        ⟨g,Finset.mem_range.mpr (by omega),Finset.mem_filter.mpr ⟨hrS,hg,h2,hd⟩⟩)
    have nextPrime (g : ℕ) (hg : g.Prime) (h2 : g ≠ 2) (hd : g ∣ 1+r) : T < g ∧ g ∈ S := by
      have gt := large g hg h2 hd
      have hcg : ¬ g ∣ c := fun h => (not_lt_of_ge (Nat.le_of_dvd hc.pos h)) ((le_max_left c T).trans_lt gt)
      exact ⟨(le_max_right c T).trans_lt gt,(shift_prime_support primeS hb hrS hg h2 hd).resolve_left hcg⟩
    obtain ⟨g,pg,dv⟩ := Nat.exists_prime_and_dvd hM
    have ng : g ≠ 2 := by
      rintro rfl
      exact (Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1+r ≠ 0)) dv
    have dvr : g ∣ 1+r := dv.trans (Nat.ordCompl_dvd _ _)
    exact Finset.mem_filter.mpr ⟨hrS,hfork,⟨g,(nextPrime g pg ng dvr).2,dvr⟩,nextPrime⟩
  have total : (∑ p ∈ S, ((S.filter fun r => r ∣ 1+p).card-1)) = (S.biUnion F).card := by
    rw [Finset.card_biUnion disj]
    exact Finset.sum_congr rfl fun p _ => (children_except_last (D p)).symm
  rw [total]
  refine (Finset.card_le_card cover).trans ?_
  have u1 := Finset.card_union_le M G
  have u2 := Finset.card_union_le (M ∪ G) U
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R3
