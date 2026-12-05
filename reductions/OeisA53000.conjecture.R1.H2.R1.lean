import OMAReductions.R_OeisA53000_conjecture_R1

-- Reduction OeisA53000.conjecture.R1.H2.R1 of step OeisA53000.conjecture.R1.H2
-- Credit: @Alewawa

namespace OMA.R_OeisA53000_conjecture_R1_H2_R1

def H1 : Prop :=
  ∀ x : ℕ, x ≤ 400000000 →
    ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + 250

def H2 : Prop :=
  ∀ x : ℕ, 400000000 < x → x < 132000000000000000000 →
    ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + 1854

/-- Legendre's conjecture from the end of the tabulated range. -/
def H3 : Prop :=
  ∀ n : ℕ, 11489125293 ≤ n →
    ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2

/-- The remaining test for a long prime gap containing exactly one square. -/
def H4 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime →
    (∀ r : ℕ, p < r → r < q → ¬r.Prime) →
    let n := p.sqrt + 1
    11489125293 < n → n ^ 2 < q → q < (n + 1) ^ 2 →
    1 + n / (n.primeFactors.card + 1) < q - n ^ 2 →
    q - n ^ 2 ≤ 1 + n.totient

open Finset

-- The telescoping comparison follows the argument by @jacklarmer.
private theorem products_from_two (s : Finset ℕ) (hs : ∀ p ∈ s, 2 ≤ p) :
    (s.card + 1).factorial ≤ ∏ p ∈ s, p ∧
      (∏ p ∈ s, p) ≤ (s.card + 1) * ∏ p ∈ s, (p - 1) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have ha2 := hs a (mem_insert_self _ _)
    have hsub : s ⊆ Ico 2 a := fun p hp =>
      mem_Ico.mpr ⟨hs p (mem_insert_of_mem hp), ha p hp⟩
    have hcard := card_le_card hsub
    rw [Nat.card_Ico] at hcard
    have hfit : s.card + 2 ≤ a := by omega
    have hfresh : a ∉ s := fun hp => (lt_irrefl a) (ha a hp)
    obtain ⟨hf, hr⟩ := ih (fun p hp => hs p (mem_insert_of_mem hp))
    rw [card_insert_of_notMem hfresh, prod_insert hfresh, prod_insert hfresh]
    constructor
    · rw [Nat.factorial_succ]
      exact Nat.mul_le_mul hfit hf
    · have hstep : a * (s.card + 1) ≤ (s.card + 2) * (a - 1) := by
        calc
          a * (s.card + 1) = ((a - 1) + 1) * (s.card + 1) := by
            rw [Nat.sub_add_cancel (by omega : 1 ≤ a)]
          _ ≤ _ := by nlinarith [show s.card + 1 ≤ a - 1 by omega]
      calc
        a * (∏ p ∈ s, p) ≤ a * ((s.card + 1) * ∏ p ∈ s, (p - 1)) :=
          Nat.mul_le_mul_left _ hr
        _ = (a * (s.card + 1)) * ∏ p ∈ s, (p - 1) := by ring
        _ ≤ ((s.card + 2) * (a - 1)) * ∏ p ∈ s, (p - 1) :=
          Nat.mul_le_mul_right _ hstep
        _ = _ := by ring

private theorem totient_bounds (n : ℕ) (hn : 0 < n) :
    n / (n.primeFactors.card + 1) ≤ n.totient ∧
      min (n / 7) 5040 ≤ n.totient := by
  have hp (p : ℕ) (h : p ∈ n.primeFactors) : 2 ≤ p :=
    (Nat.prime_of_mem_primeFactors h).two_le
  obtain ⟨hf, hr⟩ := products_from_two n.primeFactors hp
  let k := n.primeFactors.card
  have hfac : (k + 1).factorial ≤ n :=
    hf.trans (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n))
  have hpos : 0 < ∏ p ∈ n.primeFactors, (p - 1) :=
    prod_pos (fun p h => Nat.sub_pos_of_lt (hp p h))
  have hmul : n ≤ n.totient * (k + 1) := by
    apply Nat.le_of_mul_le_mul_right _ hpos
    calc
      n * (∏ p ∈ n.primeFactors, (p - 1)) =
          n.totient * ∏ p ∈ n.primeFactors, p :=
        (Nat.totient_mul_prod_primeFactors n).symm
      _ ≤ n.totient * ((k + 1) * ∏ p ∈ n.primeFactors, (p - 1)) :=
        Nat.mul_le_mul_left _ hr
      _ = _ := by rw [Nat.mul_assoc]
  have hdiv : n / (k + 1) ≤ n.totient :=
    Nat.div_le_of_le_mul (by simpa only [Nat.mul_comm] using hmul)
  refine ⟨hdiv, ?_⟩
  by_cases hk : k + 1 ≤ 7
  · have hseven : n ≤ n.totient * 7 :=
      hmul.trans (Nat.mul_le_mul_left _ hk)
    exact (min_le_left _ _).trans (Nat.div_le_of_le_mul (by
      simpa only [Nat.mul_comm] using hseven))
  · have hfact : 5040 ≤ k.factorial :=
      (by decide : 5040 ≤ (7 : ℕ).factorial).trans (Nat.factorial_le (by omega))
    have hfloor : 5040 ≤ n / (k + 1) := by
      apply (Nat.le_div_iff_mul_le (by omega)).2
      calc
        5040 * (k + 1) ≤ k.factorial * (k + 1) := Nat.mul_le_mul_right _ hfact
        _ = (k + 1).factorial := by rw [Nat.factorial_succ, Nat.mul_comm]
        _ ≤ n := hfac
    exact (min_le_right _ _).trans (hfloor.trans hdiv)

private theorem bound_from_prime {n p : ℕ} (hp : p.Prime) (hlo : n ^ 2 < p)
    (hhi : p ≤ n ^ 2 + 1 + n.totient) : OeisA53000.a n ≤ 1 + n.totient := by
  have hmin : sInf {q : ℕ | q.Prime ∧ n ^ 2 < q} ≤ p := Nat.sInf_le ⟨hp, hlo⟩
  unfold OeisA53000.a
  omega

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA53000_conjecture_R1.H2 := by
  intro h1 h2 h3 h4 n hn
  obtain ⟨hdiv, hmin⟩ := totient_bounds n (by omega)
  by_cases hsmall : n ^ 2 ≤ 400000000
  · obtain ⟨p, hp, hlo, hhi⟩ := h1 (n ^ 2) hsmall
    have h250 : 250 ≤ n.totient := (le_min (by omega) (by decide)).trans hmin
    exact bound_from_prime hp hlo (by omega)
  by_cases htable : n ≤ 11489125293
  · have hsq : n ^ 2 < 132000000000000000000 :=
      (pow_le_pow_left' htable 2).trans_lt (by decide)
    have hn' : 20000 < n := by
      by_contra! h
      exact hsmall ((pow_le_pow_left' h 2).trans (by decide))
    have h1854 : 1854 ≤ n.totient := (le_min (by omega) (by decide)).trans hmin
    obtain ⟨p, hp, hlo, hhi⟩ := h2 (n ^ 2) (by omega) hsq
    exact bound_from_prime hp hlo (by omega)
  · have htail : 11489125293 < n := by omega
    have hsucc : n - 1 + 1 = n := by omega
    obtain ⟨u, hu, hulo, huhi⟩ := h3 (n - 1) (by omega)
    rw [hsucc] at huhi
    obtain ⟨v, hv, hvlo, hvhi⟩ := h3 n htail.le
    let p := Nat.findGreatest Nat.Prime (n ^ 2)
    have hp : p.Prime := Nat.findGreatest_spec huhi.le hu
    have hup : u ≤ p := Nat.le_findGreatest huhi.le hu
    have hpn : p < n ^ 2 := by
      refine lt_of_le_of_ne (Nat.findGreatest_le _) ?_
      intro heq
      exact Nat.Prime.not_prime_pow (by decide : 2 ≤ (2 : ℕ)) (heq ▸ hp)
    let s : Set ℕ := {r | r.Prime ∧ n ^ 2 < r}
    let q := sInf s
    have hq : q.Prime ∧ n ^ 2 < q :=
      Nat.sInf_mem (show s.Nonempty from ⟨v, hv, hvlo⟩)
    have hqv : q ≤ v := Nat.sInf_le (show v ∈ s from ⟨hv, hvlo⟩)
    have hgap (r : ℕ) (hpr : p < r) (hrq : r < q) : ¬r.Prime := by
      intro hr
      by_cases hrn : r ≤ n ^ 2
      · exact Nat.findGreatest_is_greatest hpr hrn hr
      · exact Nat.notMem_of_lt_sInf hrq (show r ∈ s from ⟨hr, by omega⟩)
    have hsqrt : p.sqrt + 1 = n := by
      have heq : n - 1 = p.sqrt :=
        Nat.eq_sqrt'.2 ⟨hulo.le.trans hup, by simpa only [hsucc] using hpn⟩
      omega
    by_cases hshort : q - n ^ 2 ≤ 1 + n / (n.primeFactors.card + 1)
    · exact bound_from_prime hq.1 hq.2 (by omega)
    · have hlong := h4 p q hp hq.1 hgap
      dsimp only at hlong
      rw [hsqrt] at hlong
      have hbound := hlong htail hq.2 (hqv.trans_lt hvhi) (by omega)
      exact bound_from_prime hq.1 hq.2 (by omega)

end OMA.R_OeisA53000_conjecture_R1_H2_R1
