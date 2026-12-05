import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R1

/-!
For a path of simple prime factors, the exponent of 3 bounds the number
of vertices with 3 dividing their shift. It suffices to control paths
avoiding these vertices and starting at one of two explicit sources.
A third source, a divisor of 3^v+1, has depth at most 2v.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1


lemma twice_le_shift {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ p+1) : 2*q ≤ p+1 := by
  have h2 : 2 ∣ p+1 := by have := hp.eq_two_or_odd.resolve_left hp2; omega
  have hc : Nat.Coprime 2 q := Nat.coprime_two_left.mpr
    (Nat.odd_iff.mpr (hq.eq_two_or_odd.resolve_left hq2))
  exact Nat.le_of_dvd (Nat.succ_pos _) (hc.mul_dvd_of_dvd_of_dvd h2 hd)

lemma growth {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p ∧ p ≠ 2)
    {k : ℕ} (c : Fin (k+1) → ℕ) (hc : ∀ i, c i ∈ P)
    (edge : ∀ i : Fin k, c i.succ ∣ c i.castSucc + 1) : 2^k + 1 ≤ c 0 := by
  induction k with
  | zero => simpa using (hp _ (hc 0)).1.two_le
  | succ k ih =>
    have ht := ih (fun i => c i.succ) (fun i => hc i.succ) (fun i => edge i.succ)
    have he := twice_le_shift (hp _ (hc 0)).1 (hp _ (hc 0)).2
      (hp _ (hc (0 : Fin (k+1)).succ)).1 (hp _ (hc (0 : Fin (k+1)).succ)).2 (edge 0)
    rw [pow_succ]
    change 2^k + 1 ≤ c (0 : Fin (k+1)).succ at ht
    change 2 * c (0 : Fin (k+1)).succ ≤ c 0+1 at he
    omega

/-- Extend a path upward through ordinary primes until it reaches an arithmetic
seed or the next marked prime. The finite support bounds this recursion. -/
lemma extend {P : Finset ℕ} {S : ℕ → Prop} {L : ℕ}
    (hp : ∀ p ∈ P, Nat.Prime p ∧ p ≠ 2)
    (source : ∀ p ∈ P, S p ∨ ∃ q ∈ P, p ∣ q+1)
    (anchored : ∀ (k : ℕ) (c : Fin (k+1) → ℕ), (∀ i, c i ∈ P) →
      (∀ i : Fin k, c i.succ ∣ c i.castSucc+1) → (∀ i, ¬3 ∣ c i+1) →
      (S (c 0) ∨ ∃ q ∈ P, 3 ∣ q+1 ∧ c 0 ∣ q+1) → k ≤ L)
    (k : ℕ) (c : Fin (k+1) → ℕ) (hc : ∀ i, c i ∈ P)
    (edge : ∀ i : Fin k, c i.succ ∣ c i.castSucc+1)
    (clean : ∀ i, ¬3 ∣ c i+1) : k ≤ L := by
  rcases source _ (hc 0) with hs | ⟨q,hq,hd⟩
  · exact anchored k c hc edge clean (Or.inl hs)
  by_cases hq3 : 3 ∣ q+1
  · exact anchored k c hc edge clean (Or.inr ⟨q,hq,hq3,hd⟩)
  let d : Fin (k+2) → ℕ := Fin.cons q c
  have hdP : ∀ i, d i ∈ P := Fin.forall_fin_succ.mpr ⟨hq,hc⟩
  have hdC : ∀ i, ¬3 ∣ d i+1 := Fin.forall_fin_succ.mpr ⟨hq3,clean⟩
  have hdE : ∀ i : Fin (k+1), d i.succ ∣ d i.castSucc+1 :=
    Fin.forall_fin_succ.mpr ⟨hd,edge⟩
  exact (Nat.le_succ k).trans (extend hp source anchored (k+1) d hdP hdE hdC)
termination_by P.sup id - c 0
decreasing_by
  have ht := twice_le_shift (hp _ hq).1 (hp _ hq).2 (hp _ (hc 0)).1 (hp _ (hc 0)).2 hd
  have hpos := (hp _ (hc 0)).1.two_le
  have hqbound : q ≤ P.sup id := Finset.le_sup (f := id) hq
  change P.sup id - q < P.sup id - c 0
  omega

/-- Disjoint index intervals force distinct marked primes on a long path. -/
lemma blocks {P : Finset ℕ} {L E : ℕ} (hp : ∀ p ∈ P, Nat.Prime p ∧ p ≠ 2)
    (budget : (P.filter (fun p => 3 ∣ p+1)).card ≤ E)
    (cleanBound : ∀ (k : ℕ) (c : Fin (k+1) → ℕ), (∀ i, c i ∈ P) →
      (∀ i : Fin k, c i.succ ∣ c i.castSucc+1) → (∀ i, ¬3 ∣ c i+1) → k ≤ L)
    (k : ℕ) (c : Fin (k+1) → ℕ) (hc : ∀ i, c i ∈ P)
    (edge : ∀ i : Fin k, c i.succ ∣ c i.castSucc+1) : k ≤ (E+1)*(L+2) := by
  classical
  by_contra! long
  have anti : StrictAnti c := Fin.strictAnti_iff_succ_lt.mpr (fun i => by
    have ht := twice_le_shift (hp _ (hc i.castSucc)).1 (hp _ (hc i.castSucc)).2
      (hp _ (hc i.succ)).1 (hp _ (hc i.succ)).2 (edge i)
    have hv := (hp _ (hc i.succ)).1.two_le
    omega)
  let ix (b : Fin (E+1)) (j : Fin (L+2)) : Fin (k+1) :=
    ⟨b.val*(L+2)+j.val, by
      have h := Nat.mul_le_mul_right (L+2) b.isLt
      rw [Nat.succ_mul] at h
      omega⟩
  have hit (b : Fin (E+1)) : ∃ j : Fin (L+2), 3 ∣ c (ix b j)+1 := by
    by_contra! h
    have hb := cleanBound (L+1) (fun i => c (ix b i)) (fun i => hc _) (fun i => by
      let t := ix b i.succ
      have hj : 0 < t.val := by dsimp [t,ix]; omega
      let i' : Fin k := ⟨t.val-1,by have := t.isLt; omega⟩
      have he1 : i'.succ = ix b i.succ := Fin.ext (by change t.val-1+1=t.val; omega)
      have he0 : i'.castSucc = ix b i.castSucc := Fin.ext (by dsimp [i',t,ix])
      simpa only [← he1, ← he0] using edge i') h
    omega
  choose j hj using hit
  let F (b : Fin (E+1)) : ↥(P.filter (fun p => 3 ∣ p+1)) :=
    ⟨c (ix b (j b)),Finset.mem_filter.mpr ⟨hc _, hj b⟩⟩
  have inj : Function.Injective F := by
    intro a b eq
    have he := congrArg Fin.val (anti.injective (congrArg Subtype.val eq))
    change a.val*(L+2)+(j a).val = b.val*(L+2)+(j b).val at he
    have div (x : Fin (E+1)) : (x.val*(L+2)+(j x).val)/(L+2) = x.val := by
      rw [Nat.mul_comm x.val, Nat.mul_add_div (by omega : 0 < L+2), Nat.div_eq_of_lt (j x).isLt, Nat.add_zero]
    exact Fin.ext ((div a).symm.trans ((congrArg (fun z => z/(L+2)) he).trans (div b)))
  have hcard := Fintype.card_le_of_injective F inj
  simp only [Fintype.card_fin, Fintype.card_coe] at hcard
  omega


open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one prod_eq_two_mul)

/-- Paths beginning at a simple prime divisor of the 2-component shift. -/
def H1 : Prop :=
  ∀ E : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    (n.factorization 3 = 5 ∨ n.factorization 3 = 7 ∨ n.factorization 3 = 11 ∨
      n.factorization 3 = 13 ∨ n.factorization 3 = 19 ∨ 41 ≤ n.factorization 3) →
    (∀ d ∈ ({6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,34,35,37,38,39} : Finset ℕ),
      n.factorization 3 % (2*d) ≠ d) →
    n.factorization 3 ≤ E →
    let P := (n.primeFactors.erase 2).filter (fun p => p ≠ 3)
    ∀ (k : ℕ) (c : Fin (k+1) → ℕ), (∀ i, c i ∈ P) → (∀ i : Fin k, c i.succ ∣ c i.castSucc + 1) →
    (∀ i, ¬3 ∣ c i + 1) →
    c 0 ∣ 2^(n.factorization 2) + 1 → k ≤ K

/-- Paths beginning immediately below a simple prime congruent to 2 modulo 3. -/
def H2 : Prop :=
  ∀ E : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    (n.factorization 3 = 5 ∨ n.factorization 3 = 7 ∨ n.factorization 3 = 11 ∨
      n.factorization 3 = 13 ∨ n.factorization 3 = 19 ∨ 41 ≤ n.factorization 3) →
    (∀ d ∈ ({6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,34,35,37,38,39} : Finset ℕ),
      n.factorization 3 % (2*d) ≠ d) →
    n.factorization 3 ≤ E →
    let P := (n.primeFactors.erase 2).filter (fun p => p ≠ 3)
    ∀ (k : ℕ) (c : Fin (k+1) → ℕ), (∀ i, c i ∈ P) → (∀ i : Fin k, c i.succ ∣ c i.castSucc + 1) →
    (∀ i, ¬3 ∣ c i + 1) →
    (∃ q ∈ P, 3 ∣ q+1 ∧ c 0 ∣ q+1) → k ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R1.H2 := by
  classical
  intro hseed hmarked v
  obtain ⟨K₁, h₁⟩ := hseed v
  obtain ⟨K₂, h₂⟩ := hmarked v
  let L := max (2*v) (max K₁ K₂)
  refine ⟨(v+1)*(L+2), ?_⟩
  intro n h u hcases hres hv
  -- The following valuation count specializes the count in the parent reduction.
  let P := (n.primeFactors.erase 2).filter (fun p => p ≠ 3)
  let B := P.filter (fun p => 3 ∣ p+1)
  have hP {p : ℕ} (hp : p ∈ P) : p ∈ n.primeFactors ∧ p ≠ 2 ∧ p ≠ 3 := by
    have hh := Finset.mem_filter.mp hp
    exact ⟨(Finset.mem_erase.mp hh.1).2, (Finset.mem_erase.mp hh.1).1, hh.2⟩
  have hs : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → n.factorization p = 1 := by
    intro p hp h2 h3
    have prime := Nat.prime_of_mem_primeFactors hp
    have pos := prime.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors hp)
    have hlo : ¬ 2 ≤ n.factorization p := fun hh => h3 ((u p).mp ⟨prime, h2,
      (prime.pow_dvd_iff_le_factorization h.2.ne').mpr hh⟩)
    omega
  have hbd : 3^B.card ∣ 2*n := by
    rw [← prod_eq_two_mul h, ← Finset.prod_const]
    refine (Finset.prod_dvd_prod_of_dvd _ _ ?_).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (fun p hp => (hP (Finset.mem_filter.mp hp).1).1))
    intro p hp
    have hpr := hP (Finset.mem_filter.mp hp).1
    rw [hs p hpr.1 hpr.2.1 hpr.2.2, pow_one]
    have hmod := (Finset.mem_filter.mp hp).2
    exact Nat.dvd_of_mod_eq_zero (by omega)
  have hB := (Nat.prime_three.pow_dvd_iff_le_factorization (by have := h.2; omega : 2*n ≠ 0)).mp hbd
  rw [Nat.factorization_mul (by decide) h.2.ne', Finsupp.add_apply] at hB
  have h23 : Nat.factorization 2 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  rw [h23, zero_add] at hB
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,
    dvd_trans (by decide : 3 ∣ 3^2) ((u 3).mpr rfl).2.2, h.2.ne'⟩
  obtain ⟨hpprime,E⟩ := kernel_balance_one h h3pf (by decide) hs
  simp only [Finset.mem_singleton] at hpprime E
  let S (p : ℕ) := p ∣ 2^(n.factorization 2)+1 ∨ p ∣ 1+3^(n.factorization 3)
  have source (p : ℕ) (hp : p ∈ P) : S p ∨ ∃ q ∈ P, p ∣ q+1 := by
    have hd := (Finset.dvd_prod_of_mem (fun q : ℕ => q) hp).mul_left
      (2^(n.factorization 2+1)*3^(n.factorization 3))
    change p ∣ 2^(n.factorization 2+1)*3^(n.factorization 3)*∏ q ∈ P, q at hd
    rw [← E] at hd
    rcases (hpprime p hp).1.dvd_mul.mp hd with hd | hd
    · exact Or.inl ((hpprime p hp).1.dvd_mul.mp hd)
    · exact Or.inr ((Prime.dvd_finsetProd_iff (hpprime p hp).1.prime _).mp hd)
  apply blocks hpprime (hB.trans hv)
  apply extend hpprime source
  intro k c hc edge clean anchor
  rcases anchor with (hpow | hthree) | hmark
  · exact (h₁ n h u hcases hres hv k c hc edge clean hpow).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · have low := growth hpprime c hc edge
    have high := Nat.le_of_dvd (by positivity : 0 < 1+3^(n.factorization 3)) hthree
    have hpow : 2^k ≤ 3^(n.factorization 3) := by omega
    have h34 := Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) (n.factorization 3)
    rw [← pow_mul] at h34
    exact ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hpow.trans h34)).trans
      ((Nat.mul_le_mul_left 2 hv).trans (le_max_left _ _))
  · exact (h₂ n h u hcases hres hv k c hc edge clean hmark).trans
      ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1
