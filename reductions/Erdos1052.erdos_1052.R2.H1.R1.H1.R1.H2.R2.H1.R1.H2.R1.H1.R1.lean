import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1

theorem power_budget (x t : Nat) (hx : 5 ≤ x) (ht : 3 ≤ t) :
    t * (x + 1)^2 ≤ x^t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction k with
  | zero =>
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hx
    grind
  | succ k ih =>
    let t := 3+k
    have h : t+1 ≤ t*x := by
      have := Nat.mul_le_mul_left t (show 2 ≤ x by omega)
      dsimp [t] at *
      omega
    calc
      (t+1)*(x+1)^2 ≤ (t*x)*(x+1)^2 := Nat.mul_le_mul_right _ h
      _ = (t*(x+1)^2)*x := by ac_rfl
      _ ≤ x^t*x := Nat.mul_le_mul_right _ ih
      _ = x^(t+1) := (Nat.pow_succ x t).symm

theorem transfer_bound {p x t : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ho : Odd t) (h : p ∣ x+1) :
    p^(padicValNat p (x^t+1)) ≤ (x+1)*t := by
  letI : Fact p.Prime := ⟨hp⟩
  have hpx : ¬ p ∣ x := by
    intro bad
    exact hp.not_dvd_one ((Nat.dvd_add_right bad).mp h)
  have hlte : padicValNat p (x^t+1) = padicValNat p (x+1) + padicValNat p t := by
    simpa only [one_pow] using
      (padicValNat.pow_add_pow (p:=p) (x:=x) (y:=1) (hp.odd_of_ne_two hp2) h hpx ho)
  rw [hlte, pow_add]
  exact Nat.mul_le_mul
    (Nat.le_of_dvd (Nat.succ_pos _) pow_padicValNat_dvd)
    (Nat.le_of_dvd (ho.pos) pow_padicValNat_dvd)

theorem cofactor_lower {p x t : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hx : 5 ≤ x) (ht : 3 ≤ t) (ho : Odd t) :
    x+1 ≤ (x^t+1) / p^((x^t+1).factorization p) := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [Nat.factorization_def _ hp]
  let U := p^(padicValNat p (x^t+1))
  have hU : 0 < U := pow_pos hp.pos _
  have hdiv : U ∣ x^t+1 := pow_padicValNat_dvd
  change x+1 ≤ (x^t+1)/U
  by_cases h : p ∣ x+1
  · have hsmall : U ≤ (x+1)*t := transfer_bound hp hp2 ho h
    apply (Nat.le_div_iff_mul_le hU).mpr
    calc
      (x+1)*U ≤ (x+1)*((x+1)*t) := Nat.mul_le_mul_left _ hsmall
      _ = t*(x+1)^2 := by ring
      _ ≤ x^t := power_budget x t hx ht
      _ ≤ x^t+1 := by omega
  · have he : x+1 ∣ x^t+1 := by
      simpa only [one_pow] using ho.nat_add_dvd_pow_add_pow x 1
    have hc : (x+1).Coprime U := ((hp.coprime_iff_not_dvd.mpr h).symm).pow_right _
    have hmul : x+1 ∣ U*((x^t+1)/U) := by rwa [Nat.mul_div_cancel' hdiv]
    exact Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos _) hdiv) hU)
      (hc.dvd_of_dvd_mul_left hmul)


theorem prime_exponent_order {p q e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (he : e.Prime) (odd : Odd e) (div : p ∣ q^e+1) :
    p ∣ q+1 ∨ 2*e ∣ p-1 := by
  by_cases base : p ∣ q+1
  · exact Or.inl base
  right
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact e.Prime := ⟨he⟩
  have h0 := (ZMod.natCast_eq_zero_iff _ _).mpr div
  push_cast at h0
  have hpow : (-(q : ZMod p))^e = 1 := by
    rw [odd.neg_pow, eq_neg_of_add_eq_zero_left h0, neg_neg]
  have hne : -(q : ZMod p) ≠ 1 := by
    intro h
    apply base
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    linear_combination -h
  have hnz : -(q : ZMod p) ≠ 0 := by
    intro h
    rw [h, zero_pow he.ne_zero] at hpow
    exact zero_ne_one hpow
  have order : orderOf (-(q : ZMod p)) = e := orderOf_eq_prime hpow hne
  have hd : e ∣ p-1 := order ▸ ZMod.orderOf_dvd_card_sub_one hnz
  have cop : Nat.Coprime 2 e := Nat.prime_two.coprime_iff_not_dvd.mpr odd.not_two_dvd_nat
  apply cop.mul_dvd_of_dvd_of_dvd _ hd
  obtain ⟨j, hj⟩ := hp.odd_of_ne_two hp2
  exact ⟨j, by omega⟩

/-- With prime exponent, the two possible orders constrain the transfer prime. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r = 1)).card →
    4 ≤ n.factorization 2 →
    ∀ p : ℕ, p.Prime → p ≠ 2 → p^2 ∣ n →
    p ∣ 2^n.factorization 2+1 → ¬p^2 ∣ 2^n.factorization 2+1 →
    ∀ q ∈ n.primeFactors, q ≠ 2 → p ≠ q → 3 ≤ n.factorization q →
    Odd (n.factorization q) → q^3 ∣ n → p ∣ q^n.factorization q+1 →
    let f := n.factorization p
    let F := fun r : ℕ => r^(n.factorization r)+1
    let T := ((n.primeFactors.erase 2).erase p).erase q
    let e := n.factorization q
    let X := p^f
    let Y := q^e
    let D := ∏ r ∈ T,F r
    let U := p^((Y+1).factorization p)
    let W := q^((X+1).factorization q)
    let G := (X+Y+1)/(U*W)
    let K := (Y+1)/U
    let L := p^(1+D.factorization p)
    let V := q^((F 2).factorization q+D.factorization q)
    (3 ≤ f ∧ (∃ r ∈ T, p ∣ F r) ∧ ((0<G ∧ U*W ∣ X+Y+1 ∧ G*U=(X+1)/W+V ∧ G*W=K+L ∧
       4 ∣ L*V+G ∧ G*(2*U-1) ≤ (L+2)*V) ∧
       q+1 ≤ K ∧ (p ∣ q+1 → q+1<K) ∧ (¬p ∣ q+1 → q+1 ∣ K) ∧ G*((q+1)*U-1) ≤ (L+(q+1))*V ∧ 4 ≤ K ∧ G*(4*U-1) ≤ (L+4)*V ∧
       (q%4=1 → 6 ≤ K ∧ G*(6*U-1) ≤ (L+6)*V ∧
         ∃ r ∈ n.primeFactors, r.Prime ∧ r≠2 ∧ r≠p ∧ r≠q ∧ r ∣ K))) → e.Prime → (p ∣ q+1 ∨ 2*e ∣ p-1) → (p ∣ q+1 → U ≤ (q+1)*e) → p ≤ A

/-- Every proper odd power decomposition imposes a lower bound on the part left after removing p. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r = 1)).card →
    4 ≤ n.factorization 2 →
    ∀ p : ℕ, p.Prime → p ≠ 2 → p^2 ∣ n →
    p ∣ 2^n.factorization 2+1 → ¬p^2 ∣ 2^n.factorization 2+1 →
    ∀ q ∈ n.primeFactors, q ≠ 2 → p ≠ q → 3 ≤ n.factorization q →
    Odd (n.factorization q) → q^3 ∣ n → p ∣ q^n.factorization q+1 →
    let f := n.factorization p
    let F := fun r : ℕ => r^(n.factorization r)+1
    let T := ((n.primeFactors.erase 2).erase p).erase q
    let e := n.factorization q
    let X := p^f
    let Y := q^e
    let D := ∏ r ∈ T,F r
    let U := p^((Y+1).factorization p)
    let W := q^((X+1).factorization q)
    let G := (X+Y+1)/(U*W)
    let K := (Y+1)/U
    let L := p^(1+D.factorization p)
    let V := q^((F 2).factorization q+D.factorization q)
    (3 ≤ f ∧ (∃ r ∈ T, p ∣ F r) ∧ ((0<G ∧ U*W ∣ X+Y+1 ∧ G*U=(X+1)/W+V ∧ G*W=K+L ∧
       4 ∣ L*V+G ∧ G*(2*U-1) ≤ (L+2)*V) ∧
       q+1 ≤ K ∧ (p ∣ q+1 → q+1<K) ∧ (¬p ∣ q+1 → q+1 ∣ K) ∧ G*((q+1)*U-1) ≤ (L+(q+1))*V ∧ 4 ≤ K ∧ G*(4*U-1) ≤ (L+4)*V ∧
       (q%4=1 → 6 ≤ K ∧ G*(6*U-1) ≤ (L+6)*V ∧
         ∃ r ∈ n.primeFactors, r.Prime ∧ r≠2 ∧ r≠p ∧ r≠q ∧ r ∣ K))) → ¬ e.Prime →
    (∀ d t : ℕ, e=d*t → 2≤d → 3≤t → Odd t → q^d+1 ≤ K) → p ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.H1 := by
  rintro ⟨A, primeCase⟩ ⟨B, compositeCase⟩
  refine ⟨max A B, ?_⟩
  intro n hn hs ha p hp hp2 hsq hb hb2 q hq hq2 hpq he3 heodd hq3 hsource
  dsimp only
  intro ledger
  by_cases he : (n.factorization q).Prime
  · have horder := prime_exponent_order hp hp2 he heodd hsource
    have hsupply (h : p ∣ q+1) : p^((q^(n.factorization q)+1).factorization p) ≤ (q+1)*(n.factorization q) := by
      rw [Nat.factorization_def _ hp]
      exact transfer_bound hp hp2 heodd h
    exact (primeCase n hn hs ha p hp hp2 hsq hb hb2 q hq hq2 hpq he3 heodd hq3 hsource ledger he horder hsupply).trans (le_max_left _ _)
  · apply le_trans _ (le_max_right A B)
    apply compositeCase n hn hs ha p hp hp2 hsq hb hb2 q hq hq2 hpq he3 heodd hq3 hsource ledger he
    intro d t eq hd ht odd
    have qprime := Nat.prime_of_mem_primeFactors hq
    have qlo : 3 ≤ q := by have := qprime.two_le; omega
    have xlo : 5 ≤ q^d := by
      have h1 : 3^2 ≤ q^2 := Nat.pow_le_pow_left qlo 2
      have h2 : q^2 ≤ q^d := Nat.pow_le_pow_right qprime.pos hd
      omega
    rw [eq, pow_mul]
    exact cofactor_lower hp hp2 xlo ht odd

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1
