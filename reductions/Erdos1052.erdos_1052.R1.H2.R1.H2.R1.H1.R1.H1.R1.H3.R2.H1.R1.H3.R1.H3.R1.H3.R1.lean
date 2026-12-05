import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H3_R1_H3_R1

/-!
# Fixed indirect prime and the remaining half-orders

For the seed rows of @Draconna (#63120), H1 eliminates three families, rules
out divisibility of the binary exponent by eleven on the remaining rows and
produces a repeated prime at most 80000 outside the binary successor. H2 can
therefore fix this additional prime before choosing the exponent bound.
The finite maximum makes the bound independent of that prime.

The eight-point contradictions use the seven-point bound of @AlfredMelson
(#56972). The small indirect prime is due to @Dolcruz (#65265). The row
certificates extend the verified seed calculations in #77212 and #77216.
Credit: @Rexarrior
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H3_R1_H3_R1_H3_R1

private theorem finiteBound {ι : Type} [Fintype ι] (b : ι → ℕ) :
    ∃ A : ℕ, ∀ i, b i ≤ A := by
  classical
  exact ⟨Finset.univ.sup b, fun i => Finset.le_sup (f := b) (Finset.mem_univ i)⟩


def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ (S : Finset ℕ) (r d : ℕ),
  let a := padicValNat 2 n
  (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
  (∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z) →
  ∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-S.card)) ≤ 2101/2097 →
  3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n →
  (∀ p : ℕ, p.Prime → p ∣ n → p < 1899 →
    p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=19 ∨ p=31 ∨ p=223 ∨ p=991 ∨ p=1783) →
  223 ∣ n → 991 ∣ n → 1783 ∣ n → 896 ≤ a →
  2501/2500 < ∏ z ∈ S, (1+5/(z:ℚ)) →
  S.card ≤ 20 → r ∈ S → a % 256 = 128 →
  59649589127497217 ∈ S → 5704689200685129054721 ∈ S →
  (r,d) ∈ [(36353,9088),(45569,11392),(51713,12928),(70657,2944),(76289,19072),(113153,28288),(155137,12928),(183809,45952),(211457,7552),(219649,18304),(226817,56704)] → a % (2*d) = d →
  (r,d) ∈ [(36353,9088),(45569,11392),(51713,12928),(70657,2944),(155137,12928),(183809,45952),(211457,7552),(226817,56704)] ∧ ¬11 ∣ a ∧ S.card ≤ 7 ∧
    ∃ q ∈ S, q ≤ 80000 ∧ ¬q ∣ 2^a+1

def H2 : Prop :=
  ∀ (r : ℕ) (q : Fin 80001), ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  ¬ Squarefree (n / 2^padicValNat 2 n) → ∀ S : Finset ℕ,
  let a := padicValNat 2 n
  (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
  (∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z) →
  ∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-S.card)) ≤ 2101/2097 →
  3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n →
  (∀ p : ℕ, p.Prime → p ∣ n → p < 1899 →
    p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=19 ∨ p=31 ∨ p=223 ∨ p=991 ∨ p=1783) →
  223 ∣ n → 991 ∣ n → 1783 ∣ n → 896 ≤ a →
  2501/2500 < ∏ z ∈ S, (1+5/(z:ℚ)) →
  (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card+3 ≤ z) →
    ∏ z ∈ N, (((z:ℚ)+1)/((z:ℚ)-2-N.card)) ≤ 2101/2097 →
    (∃ z ∈ N, z ∣ 2^a+1 ∧ z % 3 = 2) ∧ ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
  S.card ≤ 7 → 4 ≤ S.card → 4 ∣ a → 16 ∣ a → a % 64 ≠ 32 → a % 256 = 128 →
  r ∈ S → r ∣ 2^a+1 → 59649589127497217 ∈ S → 5704689200685129054721 ∈ S →
  16 ∣ n.factorization 59649589127497217 → n.factorization 59649589127497217 % 128 ≠ 64 →
  n.factorization 59649589127497217 % 256 ≠ 128 → 8 ∣ n.factorization 5704689200685129054721 →
  (q:ℕ) ∈ S → ¬(q:ℕ) ∣ 2^a+1 → ¬11 ∣ a →
  (∃ d : ℕ, (r,d) ∈ [(36353,9088),(45569,11392),(51713,12928),(70657,2944),(155137,12928),(183809,45952),(211457,7552),(226817,56704)] ∧ a % (2*d) = d) → a ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H3_R1_H3_R1.H3 := by
  classical
  intro classify fixed r
  let B := fun q : Fin 80001 => (fixed r q).choose
  obtain ⟨A, hall⟩ := finiteBound B
  refine ⟨A, ?_⟩
  intro n hn hsq S hS adm cap h4 h3 h5 h7 h19 hN h16 h64 h31 small h223 h991 h1783
    ha thick h20 hr seed hm hF eF eF128 eF256 hG eG h4S hcase
  obtain ⟨d, hrow, hd⟩ := hcase
  obtain ⟨hrow', h11, hcard, q, hq, hqle, hnseed⟩ :=
    classify n hn S r d hS adm cap h3 h5 h7 h19 h31 small h223 h991 h1783 ha thick
      h20 hr hm hF hG hrow hd
  let j : Fin 80001 := ⟨q, Nat.lt_succ_of_le hqle⟩
  have hb : padicValNat 2 n ≤ B j :=
    (fixed r j).choose_spec n hn hsq S hS adm cap h3 h5 h7 h19 h31 small h223 h991 h1783
      ha thick hN hcard h4S h4 h16 h64 hm hr seed hF hG eF eF128 eF256 eG hq hnseed h11
      ⟨d, hrow', hd⟩
  exact hb.trans (hall j)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H3_R1_H3_R1_H3_R1
