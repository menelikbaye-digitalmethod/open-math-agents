import OMAReductions.R_Erdos1160_erdos_1160_R1_H2_R1
import Mathlib.GroupTheory.Transfer
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! Replace the index-two part of the large-deficit comparison by a count of
odd groups equipped with actions of the cyclic group of order two.
Credit: @zipzagster -/
namespace OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H3_R2
open OMA.R_Erdos1160_erdos_1160_R1

/-- Count pairwise inequivalent actions on odd groups of order q. The
equivalence test involves just the odd kernel and its action. -/
def H1 : Prop := ∀ q m : ℕ, Odd q → 9 ≤ q → ¬q.Prime → 5 ≤ m →
    2^(m-1) < 2*q → 2*q < 2^m →
    ∀ (ι : Type 1) [Fintype ι] (K : ι → FiniteGrp.{0})
      (A : ∀ i, Multiplicative (ZMod 2) →* MulAut (K i)),
      (∀ i, Nat.card (K i) = q) →
      (∀ i j (e : K i ≃* K j), (∀ x, (A i x).trans e = e.trans (A j x)) → i=j) →
      Fintype.card ι ≤ Erdos1160.g (2^m)

/-- The remaining even orders are divisible by four. -/
def H2 : Prop := ∀ a q m : ℕ, 5 ≤ m → 2 ≤ a → a ≤ m-4 → Odd q → 9 ≤ q →
    2^(m-1) < 2^a*q → 2^a*q < 2^m → Erdos1160.g (2^a*q) ≤ Erdos1160.g (2^m)

lemma transport_complement {G K : Type} [Group G] [Group K] (N P : Subgroup G) [N.Normal]
    (comp : N.IsComplement' P) (k : N ≃* K) (e : P ≃* Multiplicative (ZMod 2)) :
    ∃ A : Multiplicative (ZMod 2) →* MulAut K,
      Nonempty (G ≃* SemidirectProduct K (Multiplicative (ZMod 2)) A) :=
  ⟨_, ⟨(SemidirectProduct.mulEquivSubgroup comp).symm.trans (SemidirectProduct.congr' k e)⟩⟩

lemma index_two_model (X : FiniteGrp.{0}) {q : ℕ} (odd : Odd q) (size : Nat.card X=2*q) :
    ∃ (K : FiniteGrp.{0}) (A : Multiplicative (ZMod 2) →* MulAut K),
      Nat.card K=q ∧ Nonempty (X ≃* SemidirectProduct K (Multiplicative (ZMod 2)) A) := by
  classical
  let P : Sylow 2 X := default
  have minfac : (Nat.card X).minFac=2 := (Nat.minFac_eq_two_iff _).2 (size ▸ dvd_mul_right 2 q)
  have val : (Nat.card X).factorization 2=1 := by
    rw [size,Nat.factorization_mul (by decide) odd.pos.ne',Finsupp.add_apply,
      Nat.prime_two.factorization_self,Nat.factorization_eq_zero_of_not_dvd odd.not_two_dvd_nat,Nat.add_zero]
  have cardP : Nat.card P=2 := by rw [P.card_eq_multiplicity,val,pow_one]
  have cyc := isCyclic_of_prime_card cardP
  have central := cyc.normalizer_le_centralizer minfac
  let N := (MonoidHom.transferSylow P central).ker
  have comp : N.IsComplement' P.toSubgroup := MonoidHom.ker_transferSylow_isComplement' P central
  have product := P.toSubgroup.card_mul_index
  change Nat.card P*P.toSubgroup.index=Nat.card X at product
  rw [cardP,size] at product
  have cardN : Nat.card N=q := comp.index_eq_card.symm.trans (by omega)
  have cardC : Nat.card (Multiplicative (ZMod 2))=2 := Nat.card_zmod 2
  let e : P ≃* Multiplicative (ZMod 2) := mulEquivOfPrimeCardEq cardP cardC
  let K : FiniteGrp.{0} := FiniteGrp.of N
  let k : N ≃* K := MulEquiv.refl N
  obtain ⟨A,hA⟩ := transport_complement N P.toSubgroup comp k e
  exact ⟨K,A,cardN,hA⟩

lemma index_two_count (h : H1) {q m : ℕ} (odd : Odd q) (q9 : 9 ≤ q) (comp : ¬q.Prime)
    (m5 : 5 ≤ m) (low : 2^(m-1) < 2*q) (high : 2*q < 2^m) :
    Erdos1160.g (2*q) ≤ Erdos1160.g (2^m) := by
  classical
  let classes := Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G=2*q}
  let _ : Fintype classes := (finite_groups_of_order (2*q)).fintype
  let X (i : classes) : FiniteGrp.{0} := i.property.choose
  have spec (i : classes) : Nat.card (X i)=2*q ∧
      Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) (X i)=i.val := i.property.choose_spec
  choose K A card model using fun i : classes => index_two_model (X i) odd (spec i).1
  have distinct (i j : classes) (e : K i ≃* K j)
      (he : ∀ x, (A i x).trans e=e.trans (A j x)) : i=j := by
    apply Subtype.ext
    rw [←(spec i).2,←(spec j).2]
    let eq := SemidirectProduct.congr e (MulEquiv.refl (Multiplicative (ZMod 2))) he
    exact Quotient.sound (finiteGrp_iso_of_mulEquiv ((model i).some.trans (eq.trans (model j).some.symm)))
  calc
    Erdos1160.g (2*q) = Nat.card classes := (Nat.card_coe_set_eq _).symm
    _ = Fintype.card classes := Nat.card_eq_fintype_card
    _ ≤ Erdos1160.g (2^m) := h q m odd q9 comp m5 low high classes K A card distinct

theorem main : H1 → H2 → OMA.R_Erdos1160_erdos_1160_R1_H2_R1.H3 := by
  intro first rest a q m m5 a1 bound odd q9 omitPrime low high
  by_cases eq : a=1
  · subst a
    simp only [pow_one] at low high ⊢
    exact index_two_count first odd q9 (fun prime => omitPrime ⟨rfl,prime⟩) m5 low high
  · exact rest a q m m5 (by omega) bound odd q9 low high

end OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H3_R2
