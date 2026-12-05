import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R2.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R2.H2
-- Credit: @ChristFollower873461

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one prime_dvd_three_pow facts prod_eq_two_mul)
-- The path-counting proof generalizes the fixed-exponent forest of @joshuadc11.
private lemma leaf_three_or_mersenne {a v : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ a + 1) * (1 + 3 ^ v) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 3 ^ v * ∏ p ∈ P, p)
    {l : ℕ} (hlP : l ∈ P) (hleaf : ∀ q ∈ P, ¬ q ∣ l + 1) :
    3 ∣ l + 1 ∨ ∃ e ≤ l + 1, l + 1 = 2 ^ e := by
  by_cases h3 : 3 ∣ l + 1
  · exact Or.inl h3
  · right
    have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ v → c ∈ ({3} : Finset ℕ) :=
      prime_dvd_three_pow
    obtain ⟨S1, _⟩ := facts hP hK E
    have hpf : ∀ q ∈ (l + 1).primeFactors, q = 2 := by
      intro q hq
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hqd := Nat.dvd_of_mem_primeFactors hq
      by_contra hq2
      have hq3 : q ≠ 3 := by
        rintro rfl
        exact h3 hqd
      have hqP : q ∈ P := S1 q hqp hq2 (fun hm => hq3 (Finset.mem_singleton.mp hm)) l hlP hqd
      exact hleaf q hqP hqd
    have hl0 : l + 1 ≠ 0 := Nat.succ_ne_zero l
    have hprod : ∏ q ∈ (l + 1).primeFactors, q ^ (l + 1).factorization q = l + 1 :=
      Nat.prod_factorization_pow_eq_self hl0
    have heq : l + 1 = 2 ^ (l + 1).factorization 2 := by
      conv_lhs => rw [← hprod]
      by_cases h2 : 2 ∈ (l + 1).primeFactors
      · have hsub : (l + 1).primeFactors = {2} := by
          ext q
          simp only [Finset.mem_singleton]
          exact ⟨hpf q, fun e => e ▸ h2⟩
        rw [hsub, Finset.prod_singleton]
      · have hsub : (l + 1).primeFactors = ∅ := by
          ext q
          simp only [Finset.notMem_empty, iff_false]
          intro hq
          exact h2 (hpf q hq ▸ hq)
        rw [hsub, Finset.prod_empty]
        have hf0 : (l + 1).factorization 2 = 0 :=
          Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using h2)
        rw [hf0, pow_zero]
    refine ⟨(l + 1).factorization 2, ?_, heq⟩
    calc (l + 1).factorization 2 ≤ 2 ^ (l + 1).factorization 2 :=
          (Nat.lt_pow_self (by norm_num : 1 < 2)).le
      _ = l + 1 := heq.symm

private lemma exists_chain_to_leaf {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) :
    ∀ x ∈ P, ∃ (k : ℕ) (l : ℕ) (c : Fin (k + 1) → ℕ),
      l ∈ P ∧ (∀ q ∈ P, ¬ q ∣ l + 1) ∧
      c 0 = x ∧ c (Fin.last k) = l ∧
      (∀ i : Fin (k + 1), c i ∈ P) ∧ (∀ i : Fin k, c i.succ ∣ c i.castSucc + 1) := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hxP
    classical
    by_cases hleaf : ∀ q ∈ P, ¬ q ∣ x + 1
    · exact ⟨0, x, fun _ => x, hxP, hleaf, rfl, rfl, fun _ => hxP, fun i => Fin.elim0 i⟩
    · push Not at hleaf
      obtain ⟨y, hyP, hydvd⟩ := hleaf
      obtain ⟨hyp, hy2⟩ := hP y hyP
      obtain ⟨hxp, hx2⟩ := hP x hxP
      have hyodd : y % 2 = 1 := by
        rcases hyp.eq_two_or_odd with h | h
        · exact absurd h hy2
        · exact h
      have hxodd : x % 2 = 1 := by
        rcases hxp.eq_two_or_odd with h | h
        · exact absurd h hx2
        · exact h
      have h2x : 2 ∣ x + 1 := by omega
      have hcop : Nat.Coprime 2 y := by
        rw [Nat.coprime_two_left]
        exact Nat.odd_iff.mpr hyodd
      have h2y : 2 * y ∣ x + 1 := hcop.mul_dvd_of_dvd_of_dvd h2x hydvd
      have hle : 2 * y ≤ x + 1 := Nat.le_of_dvd (Nat.succ_pos x) h2y
      have hy3 : 3 ≤ y := by have := hyp.two_le; omega
      have hyx : y < x := by omega
      obtain ⟨k, l, c, hlP, hl, hc0, hcl, hcP, hcc⟩ := ih y hyx hyP
      refine ⟨k + 1, l, Fin.cons x c, hlP, hl, rfl, ?_, ?_, ?_⟩
      · rw [← Fin.succ_last k, Fin.cons_succ, hcl]
      · intro i
        refine Fin.cases hxP (fun j => hcP j) i
      · intro i
        refine Fin.cases ?_ (fun j => hcc j) i
        simp [hc0, hydvd]

private lemma chain_head_unique {a v : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ a + 1) * (1 + 3 ^ v) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 3 ^ v * ∏ p ∈ P, p) :
    ∀ (k : ℕ) (c₁ c₂ : Fin (k + 1) → ℕ),
      (∀ i : Fin (k + 1), c₁ i ∈ P) → (∀ i : Fin (k + 1), c₂ i ∈ P) →
      (∀ i : Fin k, c₁ i.succ ∣ c₁ i.castSucc + 1) →
      (∀ i : Fin k, c₂ i.succ ∣ c₂ i.castSucc + 1) →
      c₁ (Fin.last k) = c₂ (Fin.last k) → c₁ 0 = c₂ 0 := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ v → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_three_pow
  obtain ⟨_, _, S3, _⟩ := facts hP hK E
  intro k
  induction k with
  | zero =>
    intro c₁ c₂ _ _ _ _ hlast
    simpa using hlast
  | succ k ih =>
    intro c₁ c₂ hc₁P hc₂P hc₁d hc₂d hlast
    have hchild : c₁ (Fin.last k).succ = c₂ (Fin.last k).succ := by
      simpa [Fin.succ_last] using hlast
    have hd₁ : c₁ (Fin.last k).succ ∣ c₁ (Fin.last k).castSucc + 1 := hc₁d (Fin.last k)
    have hd₂ : c₁ (Fin.last k).succ ∣ c₂ (Fin.last k).castSucc + 1 := hchild ▸ hc₂d (Fin.last k)
    have hcp := hP _ (hc₁P (Fin.last k).succ)
    have hc3 : c₁ (Fin.last k).succ ∉ ({3} : Finset ℕ) := by
      intro hm
      exact h3P ((Finset.mem_singleton.mp hm) ▸ hc₁P (Fin.last k).succ)
    have hprev : c₁ (Fin.last k).castSucc = c₂ (Fin.last k).castSucc :=
      S3 _ hcp.1 hcp.2 hc3 _ (hc₁P (Fin.last k).castSucc) _ (hc₂P (Fin.last k).castSucc) hd₁ hd₂
    have h0 := ih (fun i => c₁ i.castSucc) (fun i => c₂ i.castSucc)
      (fun i => hc₁P i.castSucc) (fun i => hc₂P i.castSucc)
      (fun i => hc₁d i.castSucc) (fun i => hc₂d i.castSucc) hprev
    simpa using h0

private lemma card_le_of_forest {a v M D : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ a + 1) * (1 + 3 ^ v) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 3 ^ v * ∏ p ∈ P, p)
    (hbudget : (P.filter (fun p => 3 ∣ p+1)).card ≤ v)
    (hM : (P.filter (fun p => ∃ e ≤ p + 1, p + 1 = 2 ^ e)).card ≤ M)
    (hD : ∀ (k : ℕ) (c : Fin (k + 1) → ℕ),
      (∀ i : Fin (k + 1), c i ∈ P) → (∀ i : Fin k, c i.succ ∣ c i.castSucc + 1) → k ≤ D) :
    P.card ≤ (v + M) * (D + 1) := by
  classical
  let L := P.filter (fun l => ∀ q ∈ P, ¬ q ∣ l + 1)
  have hLsub : L ⊆ P.filter (fun p => 3 ∣ p + 1) ∪
      P.filter (fun p => ∃ e ≤ p + 1, p + 1 = 2 ^ e) := by
    intro l hl
    obtain ⟨hlP, hlleaf⟩ := Finset.mem_filter.mp hl
    rcases leaf_three_or_mersenne hP h3P E hlP hlleaf with h3 | hm
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hlP, h3⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hlP, hm⟩)
  have hLcard : L.card ≤ v + M := by
    calc L.card ≤ (P.filter (fun p => 3 ∣ p + 1) ∪
          P.filter (fun p => ∃ e ≤ p + 1, p + 1 = 2 ^ e)).card := Finset.card_le_card hLsub
      _ ≤ (P.filter (fun p => 3 ∣ p + 1)).card +
          (P.filter (fun p => ∃ e ≤ p + 1, p + 1 = 2 ^ e)).card := Finset.card_union_le _ _
      _ ≤ v + M := Nat.add_le_add hbudget hM
  have hex : ∀ x ∈ P, ∃ (k : ℕ) (l : ℕ) (c : Fin (k + 1) → ℕ),
      l ∈ L ∧ c 0 = x ∧ c (Fin.last k) = l ∧
      (∀ i : Fin (k + 1), c i ∈ P) ∧ (∀ i : Fin k, c i.succ ∣ c i.castSucc + 1) := by
    intro x hxP
    obtain ⟨k, l, c, hlP, hlleaf, hc0, hcl, hcP, hcc⟩ := exists_chain_to_leaf hP x hxP
    exact ⟨k, l, c, Finset.mem_filter.mpr ⟨hlP, hlleaf⟩, hc0, hcl, hcP, hcc⟩
  choose! K Lf C hLmem hC0 hCl hCP hCc using hex
  have hcard : P.card ≤ (L ×ˢ Finset.range (D + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun x => (Lf x, K x)) ?_ ?_
    · intro x hx
      rw [Finset.mem_coe] at hx ⊢
      refine Finset.mem_product.mpr ⟨hLmem x hx, Finset.mem_range.mpr ?_⟩
      exact Nat.lt_succ_of_le (hD (K x) (C x) (hCP x hx) (hCc x hx))
    · intro x hx y hy heq
      rw [Finset.mem_coe] at hx hy
      have hKeq : K x = K y := congrArg Prod.snd heq
      have hLeq : Lf x = Lf y := congrArg Prod.fst heq
      let c₁ : Fin (K x + 1) → ℕ := C x
      let c₂ : Fin (K x + 1) → ℕ := fun i => C y (Fin.cast (by rw [hKeq]) i)
      have huniq := chain_head_unique hP h3P E (K x) c₁ c₂ (hCP x hx)
        (fun i => hCP y hy _) (hCc x hx) (fun i => by simpa [c₂] using hCc y hy _)
        (by
          have h1 : c₁ (Fin.last (K x)) = Lf x := hCl x hx
          have h2 : c₂ (Fin.last (K x)) = Lf y := by
            dsimp [c₂]
            rw [show Fin.cast (by rw [hKeq]) (Fin.last (K x)) = Fin.last (K y) from by
              ext; exact hKeq]
            exact hCl y hy
          rw [h1, h2, hLeq])
      rw [← hC0 x hx, ← hC0 y hy]
      simpa [c₁, c₂] using huniq
  rw [Finset.card_product, Finset.card_range] at hcard
  exact hcard.trans (Nat.mul_le_mul_right (D + 1) hLcard)
def H1 : Prop :=
  ∀ E : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    (n.factorization 3 = 5 ∨ n.factorization 3 = 7 ∨ n.factorization 3 = 11 ∨
      n.factorization 3 = 13 ∨ n.factorization 3 = 19 ∨ 41 ≤ n.factorization 3) →
    (∀ d ∈ ({6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,34,35,37,38,39} : Finset ℕ),
      n.factorization 3 % (2*d) ≠ d) →
    n.factorization 3 ≤ E →
    let P := (n.primeFactors.erase 2).filter (fun p => p ≠ 3)
    (P.filter (fun p => ∃ e ≤ p+1, p+1 = 2^e)).card ≤ K
def H2 : Prop :=
  ∀ E : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    (n.factorization 3 = 5 ∨ n.factorization 3 = 7 ∨ n.factorization 3 = 11 ∨
      n.factorization 3 = 13 ∨ n.factorization 3 = 19 ∨ 41 ≤ n.factorization 3) →
    (∀ d ∈ ({6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,34,35,37,38,39} : Finset ℕ),
      n.factorization 3 % (2*d) ≠ d) →
    n.factorization 3 ≤ E →
    let P := (n.primeFactors.erase 2).filter (fun p => p ≠ 3)
    ∀ (k : ℕ) (c : Fin (k+1) → ℕ), (∀ i, c i ∈ P) → (∀ i : Fin k, c i.succ ∣ c i.castSucc + 1) → k ≤ K
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2.H2 := by
  classical
  intro hm hd v
  obtain ⟨M,hM⟩ := hm v
  obtain ⟨D,hD⟩ := hd v
  refine ⟨(v+M)*(D+1), ?_⟩
  intro n h u hcases hres hv
  classical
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
  have h3P : 3 ∉ P := fun hp => (hP hp).2.2 rfl
  have hfull := card_le_of_forest hpprime h3P E hB (hM n h u hcases hres hv) (hD n h u hcases hres hv)
  exact (Finset.card_filter_le ..).trans (hfull.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right hv M)))
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R1
