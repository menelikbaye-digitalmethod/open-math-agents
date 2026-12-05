import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R3_H2_R2

-- Reduction Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H1.R3.H2.R2.H2.R2 of step Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H1.R3.H2.R2.H2
-- Credit: @peters

/-!
For fixed odd core `c`, primes outside the simple components, together with simple
components not congruent to one modulo three, can supply at most
`cardFactors c + c.factorization 3 + 2` distinct shifted demands. The remaining
composite demands are squarefree products of at least two internal primes.

An incoming prime `q` is seven modulo eight, so it cannot divide the seed
`2 ^ a + 1`. Once its endpoint exceeds the unitary divisor sum of `c`, `q` must
divide the shift of a third, larger prime. This leaves two counts of chains,
one ending at a Mersenne prime and one ending at an internal branch point.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R3_H2_R2_H2_R2

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R3_H2_R2

/-- Mersenne endpoints whose incoming high jump extends to a third prime. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let d := fun q : ℕ => ordCompl[2] (1 + q)
      let E := S.filter (fun q => d q ∈ S ∧ 32 ∣ 1 + q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun r => 32 ∣ 1 + r ∧ d r = 1 ∧
        ∃ q ∈ E, d q = r ∧ ∃ t ∈ S, q < t ∧ q ∣ d t)).card ≤ K

/-- Branch points with at least two internal children, all one modulo three,
    whose incoming high jump extends to a third prime. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let d := fun q : ℕ => ordCompl[2] (1 + q)
      let E := S.filter (fun q => d q ∈ S ∧ 32 ∣ 1 + q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun r => 32 ∣ 1 + r ∧ Squarefree (d r) ∧
        2 ≤ (d r).primeFactors.card ∧ (∀ p ∈ (d r).primeFactors, p ∈ S ∧ p % 3 = 1) ∧
        ∃ q ∈ E, d q = r ∧ ∃ t ∈ S, q < t ∧ q ∣ d t)).card ≤ K

/-- Charge one external prime occurrence for each demand meeting the complement of P. -/
lemma outside_demand_bound {c : ℕ} {I P : Finset ℕ} {d : ℕ → ℕ} (hc : c ≠ 0)
    (hP : ∀ p ∈ P, p.Prime) (hd : (∏ r ∈ I, d r) ∣ c * ∏ p ∈ P, p) :
    (I.filter (fun r => ∃ p ∈ (d r).primeFactors, p ∉ P)).card ≤
      ArithmeticFunction.cardFactors c := by
  classical
  let V := I.filter (fun r => ∃ p ∈ (d r).primeFactors, p ∉ P)
  let f (r : ℕ) := if h : ∃ p ∈ (d r).primeFactors, p ∉ P then h.choose else 1
  have hf (r : ℕ) (hr : r ∈ V) : f r ∈ (d r).primeFactors ∧ f r ∉ P := by
    have h := (Finset.mem_filter.mp hr).2
    simpa only [f, dif_pos h] using h.choose_spec
  have hp (r : ℕ) (hr : r ∈ V) := Nat.prime_of_mem_primeFactors (hf r hr).1
  have hdiv : (∏ r ∈ V, f r) ∣ c * ∏ p ∈ P, p :=
    (Finset.prod_dvd_prod_of_dvd (s := V) f d (fun r hr => Nat.dvd_of_mem_primeFactors (hf r hr).1)).trans
      ((Finset.prod_dvd_prod_of_subset V I d (Finset.filter_subset ..)).trans hd)
  have hcop : (∏ r ∈ V, f r).Coprime (∏ p ∈ P, p) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro r hr
    apply Nat.coprime_prod_right_iff.mpr
    intro p hpP
    exact (Nat.coprime_primes (hp r hr) (hP p hpP)).mpr (fun he => (hf r hr).2 (he ▸ hpP))
  have h := cardFactors_dvd_le hc (hcop.dvd_of_dvd_mul_right hdiv)
  rw [cardFactors_prod_eq (fun r hr => (hp r hr).ne_zero),
    Finset.sum_congr rfl (fun r hr => ArithmeticFunction.cardFactors_apply_prime (hp r hr))] at h
  simpa [V] using h

lemma composite_shape {c n : ℕ} {S : Finset ℕ} (hn : n ≠ 0)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ c) (hs : n.primeFactors ⊆ S)
    (hd : n ∣ c * ∏ p ∈ S, p) (hu : n ≠ 1) (hnp : ¬ n.Prime) :
    Squarefree n ∧ 2 ≤ n.primeFactors.card := by
  have cop : n.Coprime c := Nat.coprime_of_dvd fun p hp hdvd =>
    (hS p (hs (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hn⟩))).2
  have whole : Squarefree (∏ p ∈ S, p) := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hne => ?_)
      fun p hp => (hS p hp).1.squarefree
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hS p hp).1 (hS q hq).1).mpr hne)
  have sf := whole.squarefree_of_dvd (cop.dvd_of_dvd_mul_left hd)
  refine ⟨sf, ?_⟩
  have prod := Nat.prod_primeFactors_of_squarefree sf
  by_contra! hlt
  rcases (by omega : n.primeFactors.card = 0 ∨ n.primeFactors.card = 1) with hz | ho
  · rw [Finset.card_eq_zero.mp hz, Finset.prod_empty] at prod
    exact hu prod.symm
  · obtain ⟨p, he⟩ := Finset.card_eq_one.mp ho
    have hp : p.Prime := Nat.prime_of_mem_primeFactors (n := n) (by simp [he])
    rw [he, Finset.prod_singleton] at prod
    exact hnp (prod ▸ hp)

-- Factorization from R2.H2.R3 and the quadratic-residue argument from R2.H2.R3.H2.R1.H1.R1.H2.R1.
lemma core_product {a c : ℕ} (ha : 0 < a) (hc : Odd c) (hc0 : c ≠ 0) :
    (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) = (2^a+1)*(∏ p ∈ c.primeFactors, (1+p^c.factorization p)) := by
  have hb : (2:ℕ)^a ≠ 0 := pow_ne_zero _ (by decide)
  have h2c : ¬2 ∣ c := by obtain ⟨i,hi⟩ := hc; omega
  have h2 : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hfac (p : ℕ) : (2^a*c).factorization p =
      (if 2=p then a else 0) + c.factorization p := by
    rw [Nat.factorization_mul hb hc0,Nat.prime_two.factorization_pow]
    simp [Finsupp.single_apply,eq_comm]
  have h2val : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2c
  rw [Nat.primeFactors_mul hb hc0,Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union,Finset.prod_insert h2,hfac]
  simp only [if_true,h2val,add_zero,Nat.add_comm 1 (2^a)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have he : 2 ≠ p := fun e => h2 (e ▸ hp)
  rw [hfac, if_neg he, zero_add]

lemma seed_avoid_seven (a s : ℕ) (hs : s.Prime) (h8 : s % 8 = 7) :
    ¬ s ∣ 2 ^ a + 1 := by
  intro hd
  have : Fact s.Prime := ⟨hs⟩
  have hsq := (ZMod.exists_sq_eq_two_iff (p := s) (by omega)).2 (Or.inr h8)
  have hz : (2 : ZMod s) ^ a + 1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ s).2 hd
  have he : (2 : ZMod s) ^ a = -1 := eq_neg_of_add_eq_zero_left hz
  have h4 := (ZMod.exists_sq_eq_neg_one_iff (p := s)).1 (he ▸ hsq.pow a)
  omega

lemma witness_extends {a c q : ℕ} {S : Finset ℕ} (ha : 0 < a) (hc : Odd c)
    (hqS : q ∈ S) (hS : ∀ p ∈ S, p.Prime ∧ 3 ≤ p) (hjump : 32 ∣ 1 + q)
    (large : (∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)) < q)
    (bal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p)) :
    ∃ t ∈ S, q < t ∧ q ∣ ordCompl[2] (1 + t) := by
  have hq := (hS q hqS).1
  have hq3 := (hS q hqS).2
  have hq2 : ¬ q ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
  have hn2 : ¬ 2 ∣ q := (hq.odd_of_ne_two (by omega)).not_two_dvd_nat
  have hd := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun p : ℕ => p) hqS) (2 * (2 ^ a * c))
  rw [← bal, core_product ha hc hc.pos.ne'] at hd
  have hseed := seed_avoid_seven a q hq (by omega)
  have hcore : ¬ q ∣ ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p) := fun h =>
    (not_le_of_gt large) (Nat.le_of_dvd (Finset.prod_pos (fun _ _ => by positivity)) h)
  have hshift := (hq.dvd_mul.mp hd).resolve_left (fun h => (hq.dvd_mul.mp h).elim hseed hcore)
  obtain ⟨t, ht, hqt⟩ := (hq.prime.dvd_finsetProd_iff _).mp hshift
  refine ⟨t, ht, ?_, Nat.dvd_ordCompl_of_dvd_not_dvd hqt hn2⟩
  have ht3 := (hS t ht).2
  obtain ⟨m, hm⟩ := (hS t ht).1.odd_of_ne_two (by omega)
  rw [show 1 + t = 2 * (m + 1) by omega] at hqt
  have hle := Nat.le_of_dvd (Nat.zero_lt_succ m) ((hq.dvd_mul.mp hqt).resolve_left hq2)
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R3_H2_R2.H2 := by
  classical
  intro h1 h2 c hc hpow
  obtain ⟨K₁, hK₁⟩ := h1 c hc hpow
  obtain ⟨K₂, hK₂⟩ := h2 c hc hpow
  let L := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
  refine ⟨L + 1 + (ArithmeticFunction.cardFactors c + (c.factorization 3 + 2)) + K₁ + K₂, ?_⟩
  intro a S b u d E ha hsize interval support balance
  have primes (p : ℕ) (hp : p ∈ S) := (support p hp).1
  have nonzero (p : ℕ) (_ : p ∈ S) : d p ≠ 0 := (Nat.ordCompl_pos 2 (by omega : 1+p≠0)).ne'
  have oddDiv : (∏ r ∈ S, d r) ∣ c * ∏ p ∈ S, p := odd_demands_divide balance
  let G := S.filter (fun p => p % 3 = 1)
  let B := S \ G
  let T := S.filter (fun p => 3 ∣ d p)
  have hG : G ⊆ S := Finset.filter_subset ..
  have hB (p : ℕ) (hp : p ∈ B) : p ∈ S := (Finset.mem_sdiff.mp hp).1
  have hT := OMA.R_Erdos1052_erdos_1052_R2_H2_R3.demand_budget hc.pos.ne' primes nonzero oddDiv Nat.prime_three
  change T.card ≤ _ at hT
  have subB : B ⊆ T ∪ {3} := by
    intro p hp
    obtain ⟨hin, hout⟩ := Finset.mem_sdiff.mp hp
    have hmod : p % 3 ≠ 1 := fun e => hout (Finset.mem_filter.mpr ⟨hin, e⟩)
    by_cases hz : 3 ∣ p
    · have he := ((primes p hin).dvd_iff_eq (by decide : 3 ≠ 1)).mp hz
      exact Finset.mem_union_right _ (Finset.mem_singleton.mpr he)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hin,
        Nat.dvd_ordCompl_of_dvd_not_dvd (by omega : 3 ∣ 1+p) (by decide : ¬ 2 ∣ 3)⟩)
  have bsize : B.card ≤ c.factorization 3 + 2 := by
    have h := (Finset.card_le_card subB).trans (Finset.card_union_le T {3})
    rw [Finset.card_singleton] at h
    split_ifs at hT <;> omega
  let V := S.filter (fun r => ∃ p ∈ (d r).primeFactors, p ∉ G)
  have bn : (∏ p ∈ B, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (primes p (hB p hp)).ne_zero
  have split := Finset.prod_sdiff (f := fun p : ℕ => p) hG
  have divG : (∏ r ∈ S, d r) ∣ (c * ∏ p ∈ B, p) * ∏ p ∈ G, p := by
    simpa only [B, mul_assoc, split] using oddDiv
  have vsize := outside_demand_bound (mul_ne_zero hc.pos.ne' bn) (fun p hp => primes p (hG hp)) divG
  change V.card ≤ _ at vsize
  rw [ArithmeticFunction.cardFactors_mul hc.pos.ne' bn, cardFactors_prod_eq (fun p hp => (primes p (hB p hp)).ne_zero),
    Finset.sum_congr rfl (fun p hp => ArithmeticFunction.cardFactors_apply_prime (primes p (hB p hp)))] at vsize
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at vsize
  let M := S.filter (fun r => 32 ∣ 1 + r ∧ d r = 1 ∧
    ∃ q ∈ E, d q = r ∧ ∃ t ∈ S, q < t ∧ q ∣ d t)
  let C := S.filter (fun r => 32 ∣ 1 + r ∧ Squarefree (d r) ∧
    2 ≤ (d r).primeFactors.card ∧ (∀ p ∈ (d r).primeFactors, p ∈ S ∧ p % 3 = 1) ∧
    ∃ q ∈ E, d q = r ∧ ∃ t ∈ S, q < t ∧ q ∣ d t)
  have msize : M.card ≤ K₁ := hK₁ a S ha hsize interval support balance
  have csize : C.card ≤ K₂ := hK₂ a S ha hsize interval support balance
  let X := S.filter (fun r => 32 ∣ 1 + r ∧ ¬ (d r).Prime ∧ Odd r ∧ ∃ q ∈ E, 31 * r ≤ q ∧ d q = r)
  change X.card ≤ _
  have cover : X ⊆ Finset.range (L+1) ∪ V ∪ M ∪ C := by
    intro r hr
    obtain ⟨hrS, h32, hnp, _, q, hqE, h31, heq⟩ := Finset.mem_filter.mp hr
    simp only [Finset.mem_union, Finset.mem_range]
    by_cases small : r < L + 1
    · exact Or.inl (Or.inl (Or.inl small))
    by_cases ext : r ∈ V
    · exact Or.inl (Or.inl (Or.inr ext))
    have clean (p : ℕ) (hp : p ∈ (d r).primeFactors) : p ∈ S ∧ p % 3 = 1 := by
      have hin : p ∈ G := by
        by_contra hn
        exact ext (Finset.mem_filter.mpr ⟨hrS, p, hp, hn⟩)
      exact Finset.mem_filter.mp hin
    obtain ⟨hqS, _, hqjump⟩ := Finset.mem_filter.mp hqE
    have chain := witness_extends (by omega : 0 < a) hc hqS
      (fun p hp => ⟨primes p hp, (Finset.mem_Icc.mp (interval hp)).1⟩) hqjump
      (show L < q by omega) balance
    by_cases hleaf : d r = 1
    · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hrS, h32, hleaf, q, hqE, heq, chain⟩))
    have shape := composite_shape (nonzero r hrS)
      (fun p hp => ⟨primes p hp, fun hdvd => (support p hp).2 (hdvd.trans (dvd_mul_left c (2^a)))⟩)
      (fun p hp => (clean p hp).1) ((Finset.dvd_prod_of_mem d hrS).trans oddDiv) hleaf hnp
    exact Or.inr (Finset.mem_filter.mpr ⟨hrS, h32, shape.1, shape.2, clean, q, hqE, heq, chain⟩)
  have total := Finset.card_le_card cover
  have first := Finset.card_union_le (Finset.range (L+1)) V
  have second := Finset.card_union_le (Finset.range (L+1) ∪ V) M
  have third := Finset.card_union_le (Finset.range (L+1) ∪ V ∪ M) C
  rw [Finset.card_range] at first
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R3_H2_R2_H2_R2
