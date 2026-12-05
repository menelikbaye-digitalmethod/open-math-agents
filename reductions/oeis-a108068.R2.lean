import OMAStatements.S_oeis_a108068

/-!
# Bounding multiplicity of a product of two factorials

Credit: @tsalderton-source. The witness at 720 was recorded in the project notes
for A108068 before this reduction; Kane (Integers 5 (2005), A02) gives the related
six-representation construction.

Let p be the largest prime divisor of the input n, and q the next prime.
Every factorial index is below q. Each index in [p,q) contributes exactly
one factor of p by Bertrand's postulate and Legendre's formula.

H1 concerns one large and one small index. H2 concerns two large indices.
The proof settles gaps at most two in the first case and at most six in
the second. The extra unit in H1 accounts for 0! = 1!.
-/
namespace OMA.R_oeis_a108068_R2
open Finset OMA.S_oeis_a108068
open scoped Classical

private lemma window (n : ℕ) (hn : 2 ≤ n) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧
    p ∣ n ∧ ¬q ∣ n ∧ p < q ∧ q ≤ 2*p ∧ (∀ r : ℕ, p < r → r < q → ¬r.Prime) := by
  obtain ⟨b,hb,hd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  have hne : n.primeFactors.Nonempty := ⟨b,hb.mem_primeFactors hd (by omega)⟩
  let p := n.primeFactors.max' hne
  have hm := Nat.mem_primeFactors.mp (n.primeFactors.max'_mem hne)
  have hp : Nat.Prime p := hm.1
  obtain ⟨s,hs3,hs1,hs2⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
  have hex : ∃ r : ℕ, p < r ∧ r.Prime := ⟨s,hs1,hs3⟩
  let q := Nat.find hex
  have hq : p < q ∧ q.Prime := Nat.find_spec hex
  refine ⟨p,q,hp,hq.2,hm.2.1,?_,hq.1,(Nat.find_min' hex ⟨hs1,hs3⟩).trans hs2,?_⟩
  · intro h
    exact hq.1.not_ge (n.primeFactors.le_max' q (hq.2.mem_primeFactors h (by omega)))
  · intro r hpr hrq hr
    exact hrq.not_ge (Nat.find_min' hex ⟨hpr,hr⟩)

private lemma small_valuation {p t : ℕ} (hp : p.Prime) (ht : t < 2*p) :
    t.factorial.factorization p ≤ 1 := by
  have hpp := hp.two_le
  have hlog : Nat.log p t < 2 := Nat.log_lt_of_lt_pow' (by decide) (by nlinarith)
  rw [Nat.factorization_factorial hp hlog]
  simp only [show Ico 1 2 = ({1} : Finset ℕ) by decide, sum_singleton, pow_one]
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hp.pos).mpr (by omega))

private lemma both_large {i j n p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqn : ¬q ∣ n)
    (hqp : q ≤ 2*p) (hs : p^2 ∣ n) (he : i.factorial*j.factorial=n) :
    i ∈ Ico p q ∧ j ∈ Ico p q := by
  have hiq : i < q := by
    by_contra! h
    exact hqn (he ▸ dvd_mul_of_dvd_left (hq.dvd_factorial.mpr h) _)
  have hjq : j < q := by
    by_contra! h
    exact hqn (he ▸ dvd_mul_of_dvd_right (hq.dvd_factorial.mpr h) _)
  have hn : n ≠ 0 := he ▸ mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)
  have hv := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hp.ne_zero) hn).mpr hs p
  rw [Nat.Prime.factorization_pow hp, Finsupp.single_eq_same, ← he,
    Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)] at hv
  simp only [Finsupp.add_apply] at hv
  have hvi := small_valuation hp (hiq.trans_le hqp)
  have hvj := small_valuation hp (hjq.trans_le hqp)
  constructor
  · refine mem_Ico.mpr ⟨?_,hiq⟩
    by_contra! h
    have := Nat.factorization_factorial_eq_zero_of_lt h
    omega
  · refine mem_Ico.mpr ⟨?_,hjq⟩
    by_contra! h
    have := Nat.factorization_factorial_eq_zero_of_lt h
    omega

private lemma positive_factorial_inj {i k : ℕ} (hi : 0 < i) (hk : 0 < k)
    (he : i.factorial=k.factorial) : i=k := by
  by_cases h : 1 < i ∨ 1 < k
  · exact (Nat.factorial_inj' h).mp he
  · omega

private lemma count_large {n p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hqn : ¬q ∣ n)
    (hqp : q ≤ 2*p) (hs : p^2 ∣ n) :
    a n ≤ ((Ico p q).filter fun i => ∃ j ∈ Ico p q, Nat.factorial i*j.factorial=n).card := by
  classical
  unfold a
  apply card_le_card_of_injOn Prod.fst
  · intro x hx
    have he := (mem_filter.mp hx).2
    have h := both_large hp hq hqn hqp hs he
    exact mem_filter.mpr ⟨h.1,x.2,h.2,he⟩
  · intro x hx y hy hxy
    have he := (mem_filter.mp hx).2
    have hf := (mem_filter.mp hy).2
    have hb := both_large hp hq hqn hqp hs he
    have hfirst : x.1 = y.1 := hxy
    apply Prod.ext hfirst
    have hmul : y.1.factorial*x.2.factorial = y.1.factorial*y.2.factorial := by
      rw [← hfirst]; exact he.trans (hfirst ▸ hf).symm
    apply (Nat.factorial_inj (lt_of_lt_of_le hp.one_lt (mem_Ico.mp hb.2).1)).mp
    exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos _) hmul

private lemma count_one {n p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpn : p ∣ n)
    (hqn : ¬q ∣ n) (hs : ¬p^2 ∣ n) :
    a n ≤ 2 * (((Ico p q).filter fun j => ∃ i : ℕ, 0 < i ∧ i < p ∧ i.factorial*j.factorial=n).card +
      (if ∃ j ∈ Ico p q, Nat.factorial j = n then 1 else 0)) := by
  classical
  let R := (range (n+1) ×ˢ range (n+1)).filter fun x : ℕ × ℕ => x.1.factorial*x.2.factorial=n
  let A := R.filter fun x => x.1 < p
  let J := (Ico p q).filter fun j => ∃ i : ℕ, 0 < i ∧ i < p ∧ i.factorial*j.factorial=n
  let E := ∃ j ∈ Ico p q, Nat.factorial j = n
  let U : Finset ℕ := if E then {q} else ∅
  have hp2 := hp.two_le
  have orient (x : ℕ × ℕ) (he : x.1.factorial*x.2.factorial=n) :
      (x.1 < p ∧ x.2 ∈ Ico p q) ∨ (x.2 < p ∧ x.1 ∈ Ico p q) := by
    have he' := hp.dvd_mul.mp (he ▸ hpn : p ∣ x.1.factorial*x.2.factorial)
    have hsmall : x.1 < p ∨ x.2 < p := by
      by_contra! h
      exact hs (by rw [pow_two, ← he]; exact Nat.mul_dvd_mul (hp.dvd_factorial.mpr h.1) (hp.dvd_factorial.mpr h.2))
    have up : x.1 < q ∧ x.2 < q := by
      constructor
      · by_contra! h; exact hqn (he ▸ dvd_mul_of_dvd_left (hq.dvd_factorial.mpr h) _)
      · by_contra! h; exact hqn (he ▸ dvd_mul_of_dvd_right (hq.dvd_factorial.mpr h) _)
    simp only [hp.dvd_factorial] at he'
    simp only [mem_Ico]
    omega
  have dual : R ⊆ A ∪ A.image Prod.swap := by
    intro x hx
    have he := (mem_filter.mp hx).2
    rcases orient x he with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,h.1⟩)
    · apply mem_union_right _ (mem_image.mpr ⟨x.swap,?_,Prod.swap_swap x⟩)
      apply mem_filter.mpr
      refine ⟨mem_filter.mpr ⟨?_,by simpa [mul_comm] using he⟩,h.1⟩
      have hm := mem_product.mp (mem_filter.mp hx).1
      exact mem_product.mpr ⟨hm.2,hm.1⟩
  have bounds {x : ℕ × ℕ} (hx : x ∈ A) :
      x.1 < p ∧ x.2 ∈ Ico p q ∧ x.1.factorial*x.2.factorial=n := by
    obtain ⟨hR,hp'⟩ := mem_filter.mp hx
    have he := (mem_filter.mp hR).2
    rcases orient x he with h|h
    · exact ⟨hp',h.2,he⟩
    · exact False.elim (hp'.not_ge (mem_Ico.mp h.2).1)
  let code := fun x : ℕ × ℕ => if x.1 = 0 then q else x.2
  have hc : A.card ≤ (J ∪ U).card := by
    apply card_le_card_of_injOn code
    · intro x hx
      obtain ⟨hi,hj,he⟩ := bounds hx
      by_cases hz : x.1 = 0
      · have hE : E := ⟨x.2,hj,by simpa [hz] using he⟩
        exact mem_union_right _ (by simp [U,hE,code,hz])
      · exact mem_union_left _ (by
          simp only [code,if_neg hz]
          exact mem_filter.mpr ⟨hj,x.1,Nat.pos_of_ne_zero hz,hi,he⟩)
    · intro x hx y hy hxy
      obtain ⟨_,hxj,hxe⟩ := bounds hx
      obtain ⟨_,hyj,hye⟩ := bounds hy
      have hxlt := (mem_Ico.mp hxj).2
      have hylt := (mem_Ico.mp hyj).2
      by_cases hxz : x.1=0 <;> by_cases hyz : y.1=0 <;> simp [code,hxz,hyz] at hxy
      · apply Prod.ext (hxz.trans hyz.symm)
        apply (Nat.factorial_inj (by have := (mem_Ico.mp hxj).1; omega)).mp
        simpa [hxz,hyz] using hxe.trans hye.symm
      · omega
      · omega
      · apply Prod.ext _ hxy
        apply positive_factorial_inj (Nat.pos_of_ne_zero hxz) (Nat.pos_of_ne_zero hyz)
        apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos y.2)
        simpa [hxy] using hxe.trans hye.symm
  have hU : U.card = (if E then 1 else 0) := by by_cases h:E <;> simp [U,h]
  have h0 := card_le_card dual
  have h1 := card_union_le A (A.image Prod.swap)
  have h2 := card_image_le (s:=A) (f:=Prod.swap)
  have h3 := card_union_le J U
  change R.card ≤ 2*(J.card + (if E then 1 else 0))
  omega

/-- The previously recorded witness n=720. Only indices 0 through 6 are needed. -/
private lemma six_at_720 : a 720 = 6 := by
  let T := (range 7 ×ˢ range 7).filter fun x : ℕ × ℕ => x.1.factorial*x.2.factorial=720
  have small (i : ℕ) (h : i.factorial ≤ 720) : i < 7 := by
    by_contra! h7
    have := Nat.factorial_le h7
    have : 5040 ≤ i.factorial := this
    omega
  have he : ((range (720+1) ×ˢ range (720+1)).filter fun x : ℕ × ℕ =>
      x.1.factorial*x.2.factorial=720) = T := by
    ext x
    simp only [T,mem_filter,mem_product,mem_range]
    constructor
    · rintro ⟨_,h⟩
      have h₁ := Nat.le_mul_of_pos_right x.1.factorial (Nat.factorial_pos x.2)
      have h₂ := Nat.le_mul_of_pos_left x.2.factorial (Nat.factorial_pos x.1)
      exact ⟨⟨small _ (by omega),small _ (by omega)⟩,h⟩
    · omega
  unfold a
  rw [he]
  decide +kernel

/-- Only one index reaches p. Count distinct large indices that have a positive
    factorial complement, correcting for the second representation of 1. -/
def H1 : Prop := ∀ n p q : ℕ, p.Prime → q.Prime → p ∣ n → ¬q ∣ n →
    (∀ r : ℕ, p < r → r < q → ¬r.Prime) → p+2 < q → q ≤ 2*p → ¬p^2 ∣ n →
    ((Ico p q).filter fun j => ∃ i : ℕ, 0 < i ∧ i < p ∧ i.factorial*j.factorial=n).card +
      (if ∃ j ∈ Ico p q, Nat.factorial j = n then 1 else 0) ≤ 3

/-- Both indices reach p. It suffices to bound the number of indices in the
    prime gap whose factorial complement is another factorial in the gap. -/
def H2 : Prop := ∀ n p q : ℕ, p.Prime → q.Prime → p ∣ n → ¬q ∣ n →
    (∀ r : ℕ, p < r → r < q → ¬r.Prime) → p+6 < q → q ≤ 2*p → p^2 ∣ n →
    ((Ico p q).filter fun i => ∃ j ∈ Ico p q, Nat.factorial i*j.factorial=n).card ≤ 6

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a108068.main := by
  classical
  intro h₁ h₂
  refine ⟨⟨720,six_at_720⟩,?_⟩
  rintro x ⟨n,rfl⟩
  by_cases hn : n ≤ 1
  · interval_cases n <;> decide +kernel
  obtain ⟨p,q,hp,hq,hpn,hqn,hpq,hqp,hgap⟩ := window n (by omega)
  by_cases hs : p^2 ∣ n
  · apply (count_large hp hq hqn hqp hs).trans
    by_cases h : p+6 < q
    · exact h₂ n p q hp hq hpn hqn hgap h hqp hs
    · apply (card_filter_le _ _).trans
      rw [Nat.card_Ico]
      omega
  · apply (count_one hp hq hpn hqn hs).trans
    suffices h : ((Ico p q).filter fun j => ∃ i : ℕ, 0 < i ∧ i < p ∧ i.factorial*j.factorial=n).card +
        (if ∃ j ∈ Ico p q, Nat.factorial j = n then 1 else 0) ≤ 3 by omega
    by_cases h : p+2 < q
    · exact h₁ n p q hp hq hpn hqn hgap h hqp hs
    · have hh := card_filter_le (Ico p q) (fun j => ∃ i : ℕ, 0 < i ∧ i < p ∧ i.factorial*j.factorial=n)
      rw [Nat.card_Ico] at hh
      split <;> omega

end OMA.R_oeis_a108068_R2
