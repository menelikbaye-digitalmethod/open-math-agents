import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1

/-- In the multiplicative balance, each simple odd prime is supplied by
the seed, the fixed core, or the shift of a strictly larger prime. -/
def H1 : Prop :=
  ∀ (a c σ : ℕ) (S : Finset ℕ),
    (∀ p ∈ S, p.Prime ∧ Odd p) →
    ((2^a+1)*σ)*(∏ p ∈ S, (1+p)) = (2*(2^a*c))*(∏ p ∈ S, p) →
    ∀ p ∈ S, p ∣ 2^a+1 ∨ p ∣ σ ∨ ∃ t ∈ S, p < t ∧ p ∣ 1+t

/-- Sieve only the occupied direct divisors of the exponential seed. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ (T : Finset ℕ) (B : ℕ), (∀ r ∈ T, r.Prime ∧ r ≠ 2) ∧
      ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      (S.filter (fun p =>
        (S.filter (fun q => 3 < q ∧ ordCompl[2] (1+q) = 1 ∧ q ∣ 1+p)).Nonempty ∧
        p ∣ 2^a+1 ∧ ∀ r ∈ T, ¬ r ∣ 1+p)).card ≤ B

/-- Sieve interior vertices of length-two divisibility chains away from
the seed and the fixed core. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ (T : Finset ℕ) (B : ℕ), (∀ r ∈ T, r.Prime ∧ r ≠ 2) ∧
      ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      (S.filter (fun p =>
        (S.filter (fun q => 3 < q ∧ ordCompl[2] (1+q) = 1 ∧ q ∣ 1+p)).Nonempty ∧
        (¬ p ∣ 2^a+1) ∧ (¬ p ∣ ∏ v ∈ c.primeFactors, (1+v^c.factorization v)) ∧
        (∃ t ∈ S, p < t ∧ p ∣ 1+t) ∧ ∀ r ∈ T, ¬ r ∣ 1+p)).card ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2.H1 := by
  classical
  intro htrace hseed hchain c hc hpower
  obtain ⟨T,K,hT,hK⟩ := hseed c hc hpower
  obtain ⟨U,L,hU,hL⟩ := hchain c hc hpower
  let σ := ∏ v ∈ c.primeFactors, (1+v^c.factorization v)
  refine ⟨T ∪ U, σ.primeFactors.card + K + L, ?_, ?_⟩
  · intro r hr
    exact (Finset.mem_union.mp hr).elim (hT r) (hU r)
  intro a S b u ha hsize hint hp hbal
  let occupied (p : ℕ) := (S.filter (fun q => 3 < q ∧ ordCompl[2] (1+q) = 1 ∧ q ∣ 1+p)).Nonempty
  let seed := S.filter (fun p => occupied p ∧ p ∣ 2^a+1 ∧ ∀ r ∈ T, ¬ r ∣ 1+p)
  let chain := S.filter (fun p => occupied p ∧ (¬ p ∣ 2^a+1) ∧ (¬ p ∣ σ) ∧
    (∃ t ∈ S, p < t ∧ p ∣ 1+t) ∧ ∀ r ∈ U, ¬ r ∣ 1+p)
  have hsc : seed.card ≤ K := hK a S ha hsize hint hp hbal
  have hcc : chain.card ≤ L := hL a S ha hsize hint hp hbal
  have balance : ((2^a+1)*σ)*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) := by
    simpa only [u,b,OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2.sigma_power_two_times (by omega : 0<a) hc,σ] using hbal
  have cover : S.filter (fun p => occupied p ∧ ∀ r ∈ T ∪ U, ¬ r ∣ 1+p) ⊆
      (σ.primeFactors ∪ seed) ∪ chain := by
    intro p h
    obtain ⟨hS,ho,hs⟩ := Finset.mem_filter.mp h
    by_cases hd : p ∣ σ
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Nat.mem_primeFactors.mpr
        ⟨(hp p hS).1,hd,(Finset.prod_pos fun v _ => by omega : 0 < σ).ne'⟩))
    by_cases he : p ∣ 2^a+1
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨hS,ho,he,fun r hr => hs r (Finset.mem_union_left _ hr)⟩))
    have tr := htrace a c σ S (fun q hq => ⟨(hp q hq).1,(hp q hq).1.odd_of_ne_two
      (by have := (Finset.mem_Icc.mp (hint hq)).1; omega)⟩) balance p hS
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨hS,ho,he,hd,(tr.resolve_left he).resolve_left hd,fun r hr => hs r (Finset.mem_union_right _ hr)⟩)
  exact (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hsc _)) hcc))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1
