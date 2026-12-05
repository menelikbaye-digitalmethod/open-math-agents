import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H2_R2

/-! For an even terminal fork with two Mersenne leaves, a sufficiently long
Cunningham chain restricts each leaf exponent independently. The periods
4, 10, 12, 18 and 28 enter as soon as the chain reaches that length. Thus
a full chain forces both exponents to be 1 modulo 1260. With at least four
leaves the mod-5 product instead gives a multiple-of-four multiplicity.
The finitely many small least leaves cost at most four in the uniform bound.

The prime-chain orbit argument is adapted from @sepivip's ancestor reduction
(PR 46628). The terminal-leaf formulation is due to @romius (PR 74029).
-/
-- Credit: @dotneet

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H2_R2_H2_R1

open Finset
open scoped Classical

/-- The complete residue orbit for each prime only requires as many links as
its own period. The argument follows the parent reduction's orbit_sieve. -/
private theorem chain_factors {g j : ℕ} (large : 29 ≤ g)
    (chain : ∀ i < j, (2^(i+1)*g+1).Prime) :
    ∀ l ∈ ({5,11,13,19,29} : Finset ℕ), l-1 ≤ j → l ∣ g := by
  have orbit (l : ℕ) (low : 1 < l) (high : l ≤ g) (len : l-1 ≤ j)
      (cycle : ∀ r : Fin l, 0 < r.val → ∃ i : Fin (l-1), l ∣ 2^(i.val+1)*r.val+1) : l ∣ g := by
    by_contra h
    let r : Fin l := ⟨g%l,Nat.mod_lt _ (by omega)⟩
    obtain ⟨i,hit⟩ := cycle r (Nat.pos_of_ne_zero (fun e => h (Nat.dvd_of_mod_eq_zero e)))
    have eqn := ((Nat.mod_modEq g l).mul_left (2^(i.val+1))).add_right 1
    have div := Nat.modEq_zero_iff_dvd.mp (eqn.symm.trans (Nat.modEq_zero_iff_dvd.mpr hit))
    have below : g ≤ 2^(i.val+1)*g := Nat.le_mul_of_pos_left _ (by positivity)
    rcases (Nat.dvd_prime (chain i.val (by omega))).mp div with h|h <;> omega
  intro l hl len
  simp only [mem_insert, mem_singleton] at hl
  rcases hl with rfl|rfl|rfl|rfl|rfl <;>
    exact orbit _ (by decide) (by omega) len (by decide +kernel)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
/-- Residue constraints on both prime exponents when a 28-link chain ends
in a product of two Mersenne primes. -/
private theorem exponent_sieve {e f j : ℕ} (he : e.Coprime 1260) (hf : f.Coprime 1260)
    (chain : ∀ l ∈ ({5,11,13,19,29} : Finset ℕ), l-1 ≤ j → l ∣ ((2^e-1)*(2^f-1)-1)) :
    (∀ D ∈ ({4,10,12,18,28} : Finset ℕ), D ≤ j → e % D = 1 ∧ f % D = 1) := by
  have ep : 0 < e := by by_contra! h; simp [show e = 0 by omega] at he
  have fp : 0 < f := by by_contra! h; simp [show f = 0 by omega] at hf
  have ea : 1 < 2^e := Nat.one_lt_pow ep.ne' (by decide)
  have fa : 1 < 2^f := Nat.one_lt_pow fp.ne' (by decide)
  have test (l D : ℕ) (lm : l ∈ ({5,11,13,19,29} : Finset ℕ)) (hD : 0 < D)
      (len : l-1 ≤ j) (part : D ∣ 1260) (period : (2 : ZMod l)^D = 1)
      (four : D = 28 → e % 4 = 1 ∧ f % 4 = 1)
      (table : ∀ a b : Fin D, a.val.Coprime D → b.val.Coprime D →
        (D = 28 → a.val%4=1 ∧ b.val%4=1) →
        ((2:ZMod l)^a.val-1)*((2:ZMod l)^b.val-1)=1 → a.val=1 ∧ b.val=1) :
      e % D = 1 ∧ f % D = 1 := by
    have reduce (n : ℕ) : (2:ZMod l)^n=(2:ZMod l)^(n%D) := by
      conv_lhs => rw [← Nat.mod_add_div n D, pow_add, pow_mul, period]
      simp
    have pos : 1 ≤ (2^e-1)*(2^f-1) := Nat.mul_pos (by omega) (by omega)
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr (chain l lm len)
    rw [Nat.cast_sub pos, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2^e),
      Nat.cast_sub (by omega : 1 ≤ 2^f)] at hz
    push_cast at hz
    rw [reduce e, reduce f] at hz
    refine table ⟨e%D, Nat.mod_lt _ hD⟩ ⟨f%D, Nat.mod_lt _ hD⟩ ?_ ?_ ?_ (sub_eq_zero.mp hz)
    · change Nat.gcd (e%D) D = 1
      rw [← Nat.gcd_rec, Nat.gcd_comm]
      exact he.coprime_dvd_right part
    · change Nat.gcd (f%D) D = 1
      rw [← Nat.gcd_rec, Nat.gcd_comm]
      exact hf.coprime_dvd_right part
    · intro h
      subst D
      simpa [Nat.mod_mod_of_dvd e (by decide : 4 ∣ 28), Nat.mod_mod_of_dvd f (by decide : 4 ∣ 28)] using four rfl
  have at4 (h : 4 ≤ j) : e%4=1 ∧ f%4=1 := test 5 4 (by decide) (by decide) h (by decide) (by decide) (by intro h; omega) (by decide +kernel)
  intro D mem len
  simp only [mem_insert,mem_singleton] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · exact at4 len
  · exact test 11 10 (by decide) (by decide) len (by decide) (by decide) (by intro h; omega) (by decide +kernel)
  · exact test 13 12 (by decide) (by decide) len (by decide) (by decide) (by intro h; omega) (by decide +kernel)
  · exact test 19 18 (by decide) (by decide) len (by decide) (by decide) (by intro h; omega) (by decide +kernel)
  · exact test 29 28 (by decide) (by decide) len (by decide) (by decide) (fun _ => at4 (by omega)) (by decide +kernel)


private theorem pow_mod_five (n b : ℕ) (h : b^4 % 5 = 1) :
    b^n % 5 = b^(n%4) % 5 := by
  calc
    _ = (b^(n%4) * (b^4)^(n/4)) % 5 := by
      conv_lhs => rw [← Nat.mod_add_div n 4, pow_add, pow_mul]
    _ = _ := by
      rw [Nat.mul_mod, Nat.pow_mod (b^4), h, one_pow]
      simp

private theorem mersenne_mod_five (e : ℕ) (he : Odd e) :
    (2^e-1) % 5 = if e%4=3 then 2 else 1 := by
  have hp := pow_mod_five e 2 (by decide)
  have po : 0 < 2^e := by positivity
  obtain ⟨k,hk⟩ := he
  have hor : e%4=1 ∨ e%4=3 := by omega
  rcases hor with h | h <;> rw [h] at hp ⊢ <;> norm_num at hp ⊢ <;> omega

theorem four_dvd_card_odd_mersenne_prod {E : Finset ℕ}
    (hodd : ∀ e ∈ E, Odd e)
    (hprod : (∏ e ∈ E, (2^e-1 : ℕ)) % 5 = 1) :
    4 ∣ (E.filter (fun e => e%4=3)).card := by
  have aux (S : Finset ℕ) (hs : ∀ e ∈ S, Odd e) :
      (∏ e ∈ S, (2^e-1 : ℕ)) % 5 = 2^(S.filter (fun e => e%4=3)).card % 5 := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      have odda := hs a (mem_insert_self _ _)
      have ih' := ih (fun e he => hs e (mem_insert_of_mem he))
      rw [prod_insert ha, Nat.mul_mod, mersenne_mod_five a odda, ih', filter_insert]
      by_cases h : a%4=3
      · simp only [h, if_true]
        rw [card_insert_of_notMem (fun h' => ha (mem_filter.mp h').1), pow_succ]
        simp [Nat.mul_comm, Nat.mul_mod_mod]
      · simp [h]
  rw [aux E hodd, pow_mod_five _ 2 (by decide)] at hprod
  apply Nat.dvd_of_mod_eq_zero
  generalize h : (E.filter (fun e => e%4=3)).card % 4 = k at *
  have hk : k < 4 := h ▸ Nat.mod_lt _ (by decide)
  interval_cases k <;> norm_num at *


private theorem coprime_period {e : ℕ} (ep : e.Prime) (large : 7 < e) : e.Coprime 1260 := by
  apply ep.coprime_iff_not_dvd.mpr
  intro h
  have mem := Nat.mem_primeFactors.mpr ⟨ep,h,(by decide : 1260 ≠ 0)⟩
  rw [show (1260:ℕ).primeFactors = {2,3,5,7} by decide +kernel] at mem
  simp only [mem_insert,mem_singleton] at mem
  omega

private theorem fork_class {E : Finset ℕ} (ne : E.Nonempty) (even : Even E.card)
    (pr : ∀ e ∈ E, e.Prime) {p j : ℕ} (least : p+1 = 2^E.min' ne)
    (chain : ∀ i < j, (2^(i+1)*((∏ e ∈ E, (2^e-1 : ℕ))-1)+1).Prime) :
    p ∈ ({3,7,31,127} : Finset ℕ) ∨
    (7 < E.min' ne ∧ E.card=2 ∧ ∀ e ∈ E, ∀ D ∈ ({4,10,12,18,28} : Finset ℕ),
      D ≤ j → e%D=1) ∨
    (7 < E.min' ne ∧ 4 ≤ E.card ∧ (4 ≤ j → 4 ∣ (E.filter fun e => e%4=3).card)) := by
  have minpr := pr _ (E.min'_mem ne)
  by_cases small : E.min' ne ≤ 7
  · left
    generalize E.min' ne = e at small minpr least
    have hcases : e = 2 ∨ e = 3 ∨ e = 5 ∨ e = 7 := by
      interval_cases e <;> first | decide | exact absurd minpr (by decide)
    rcases hcases with rfl|rfl|rfl|rfl <;> norm_num at least <;> simp [mem_insert, mem_singleton] <;> omega
  have big (e) (he : e ∈ E) : 7 < e := lt_of_lt_of_le (by omega : 7 < E.min' ne) (E.min'_le e he)
  let P := ∏ e ∈ E, (2^e-1 : ℕ)
  have scale (e) (he : e ∈ E) : 256 ≤ 2^e :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by have := big e he; omega : 8 ≤ e)
  have Ppos : 0 < P := Finset.prod_pos fun e he => by have := scale e he; omega
  have sizeable : 29 ≤ P-1 := by
    have bound := Nat.le_of_dvd Ppos (dvd_prod_of_mem (fun e : ℕ => 2^e-1) (E.min'_mem ne))
    have := scale _ (E.min'_mem ne)
    omega
  have orbit := chain_factors sizeable chain
  have poscard := card_pos.mpr ne
  by_cases pair : E.card = 2
  · right; left
    refine ⟨by omega, pair, ?_⟩
    obtain ⟨a,b,hab,eqE⟩ := Finset.card_eq_two.mp pair
    have aE : a ∈ E := by simp [eqE]
    have bE : b ∈ E := by simp [eqE]
    have hP : P = (2^a-1)*(2^b-1) := by simp [P,eqE,hab]
    rw [hP] at orbit
    have out := exponent_sieve (coprime_period (pr a aE) (big a aE))
      (coprime_period (pr b bE) (big b bE)) orbit
    intro e he D hD len
    rw [eqE, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl
    · exact (out D hD len).1
    · exact (out D hD len).2
  · right; right
    obtain ⟨s, hs⟩ := even
    refine ⟨by omega, by omega, ?_⟩
    intro len
    have h5 := orbit 5 (by decide) len
    have hdiv := Nat.mod_eq_zero_of_dvd h5
    apply four_dvd_card_odd_mersenne_prod (fun e he => (pr e he).odd_of_ne_two (by have := big e he; omega))
    change P % 5 = 1
    omega

private theorem split_count {W S : Finset ℕ} {A B : ℕ → Prop} {K L : ℕ}
    (sub : W ⊆ S)
    (left : ∀ X ⊆ S, (∀ p ∈ X, A p) → X.card ≤ K)
    (right : ∀ X ⊆ S, (∀ p ∈ X, B p) → X.card ≤ L)
    (classify : ∀ p ∈ W, p ∈ ({3,7,31,127} : Finset ℕ) ∨ A p ∨ B p) :
    W.card ≤ 4+K+L := by
  classical
  let X := W.filter A
  let Y := W.filter B
  have cover : W ⊆ ({3,7,31,127} ∪ X) ∪ Y := by
    intro p hp
    rcases classify p hp with h|h|h
    · exact mem_union_left _ (mem_union_left _ h)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp,h⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨hp,h⟩)
  have hX := left X (fun x hx => sub (mem_filter.mp hx).1) (fun x hx => (mem_filter.mp hx).2)
  have hY := right Y (fun x hx => sub (mem_filter.mp hx).1) (fun x hx => (mem_filter.mp hx).2)
  have sum := (card_le_card cover).trans (card_union_le _ _)
  have sum2 := card_union_le ({3,7,31,127} : Finset ℕ) X
  rw [show ({3,7,31,127}:Finset ℕ).card = 4 by decide] at sum2
  omega

/-- Bound the least leaves at two-factor forks surviving the period tests. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 1 ≤ a.factorization 2 → 4 ≤ S.card → S ⊆ Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1+p)) = (2*b) * (∏ p ∈ S, p) →
      ∀ W ⊆ S, (∀ p ∈ W, ∃ q ∈ S, q ∣ 2^(2^a.factorization 2)+1 ∧
        ∃ j ∈ Icc 1 28, ∃ (E : Finset ℕ) (hE : E.Nonempty), Even E.card ∧
          (∀ e ∈ E, e.Prime ∧ 2^e-1 ∈ S) ∧
          q-1 = 2^j*((∏ e ∈ E, (2^e-1 : ℕ))-1) ∧
          (∀ i < j, 2^(i+1)*((∏ e ∈ E, (2^e-1 : ℕ))-1)+1 ∈ S) ∧
          p+1 = 2^(E.min' hE) ∧ (q-1).factorization 2 = j+E.min' hE ∧
          7 < E.min' hE ∧ E.card = 2 ∧
          ∀ e ∈ E, ∀ D ∈ ({4,10,12,18,28} : Finset ℕ), D ≤ j → e%D=1) → W.card ≤ K

/-- Bound the least leaves at forks with at least four factors and the required parity count. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 1 ≤ a.factorization 2 → 4 ≤ S.card → S ⊆ Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1+p)) = (2*b) * (∏ p ∈ S, p) →
      ∀ W ⊆ S, (∀ p ∈ W, ∃ q ∈ S, q ∣ 2^(2^a.factorization 2)+1 ∧
        ∃ j ∈ Icc 1 28, ∃ (E : Finset ℕ) (hE : E.Nonempty), Even E.card ∧
          (∀ e ∈ E, e.Prime ∧ 2^e-1 ∈ S) ∧
          q-1 = 2^j*((∏ e ∈ E, (2^e-1 : ℕ))-1) ∧
          (∀ i < j, 2^(i+1)*((∏ e ∈ E, (2^e-1 : ℕ))-1)+1 ∈ S) ∧
          p+1 = 2^(E.min' hE) ∧ (q-1).factorization 2 = j+E.min' hE ∧
          7 < E.min' hE ∧ 4 ≤ E.card ∧
          (4 ≤ j → 4 ∣ (E.filter fun e => e%4=3).card)) → W.card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H2_R2.H2 := by
  intro first second c hc powerful
  obtain ⟨K, hK⟩ := first c hc powerful
  obtain ⟨L, hL⟩ := second c hc powerful
  refine ⟨4+K+L, ?_⟩
  intro a S b u ha va cardS subS primes balance W subW witnesses
  refine split_count subW (hK a S ha va cardS subS primes balance)
    (hL a S ha va cardS subS primes balance) ?_
  intro p hp
  obtain ⟨q,hq,div,j,rangej,E,hE,even,leaves,shape,chain,least,valuation⟩ := witnesses p hp
  have classif := fork_class hE even (fun e he => (leaves e he).1) least
    (j:=j) (fun i hi => (primes _ (chain i hi)).1)
  rcases classif with small | two | four
  · exact Or.inl small
  · exact Or.inr (Or.inl ⟨q,hq,div,j,rangej,E,hE,even,leaves,shape,chain,least,valuation,two⟩)
  · exact Or.inr (Or.inr ⟨q,hq,div,j,rangej,E,hE,even,leaves,shape,chain,least,valuation,four⟩)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H2_R2_H2_R1
