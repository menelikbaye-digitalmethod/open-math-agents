import OMAReductions.R_oeis_a367711_R1
import Mathlib

/-!
# Neighbors of a possible prime fixed point of A367711

Credit: @ECqwq. The newest-first indexing and minimum-candidate arguments
follow @fundedkaizen's public proof of the sibling permutation step (PR 172144).
If a prime p appears after the first term, its predecessor x is composite
and x + 4 ≥ 2p; its successor is at least 2p. The prime-index hypothesis
therefore only concerns neighboring terms. It makes no reference to the
value at the prime index itself.
-/

namespace OMA.R_oeis_a367711_R1_H2_R1

open OMA.S_oeis_a367711

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → ¬ n.Prime → a n = n → n = 9

def H2 : Prop := ∀ p : ℕ, p.Prime →
  (a (p - 1)).Prime ∨ a (p - 1) + 4 < 2 * p ∨ a (p + 1) < 2 * p

lemma len (k : ℕ) : (terms k).length = k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

lemma at_index (k : ℕ) : a (k+1) = (terms k).headD 0 := by
  have ha : a (k+1) = (terms (k+1)).reverse.getD k 0 := by
    unfold a
    rw [if_neg (by omega)]
    rfl
  rw [ha, show terms (k+1) = next (terms k) :: terms k by rfl, List.reverse_cons,
    List.getD_append _ _ _ _ (by rw [List.length_reverse, len]; omega)]
  cases k with
  | zero => rfl
  | succ k =>
    rw [show terms (k+1) = next (terms k) :: terms k by rfl, List.reverse_cons,
      List.getD_append_right _ _ _ _ (by rw [List.length_reverse, len])]
    simp [len]

lemma mem_le_sum (l : List ℕ) (x : ℕ) (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons y t ih =>
    rcases List.mem_cons.mp h with rfl | hx
    · simp
    · have := ih hx
      simp only [List.sum_cons]
      omega

lemma guide_ge_two {x : ℕ} (hx : 2 ≤ x) : 2 ≤ sopfr x := by
  have hp := Nat.minFac_prime (by omega : x ≠ 1)
  have hm := (Nat.mem_primeFactorsList (by omega : x ≠ 0)).mpr ⟨hp, Nat.minFac_dvd x⟩
  exact le_trans hp.two_le (mem_le_sum _ _ hm)

lemma next_mem (k : ℕ) (hk : 2 ≤ a (k+1)) :
    0 < a (k+2) ∧ a (k+2) ∉ terms k ∧ 1 < Nat.gcd (a (k+2)) (sopfr (a (k+1))) := by
  rw [at_index k] at hk ⊢
  rw [at_index (k+1)]
  have hg := guide_ge_two hk
  let g := sopfr ((terms k).headD 0)
  let choices := {x : ℕ | 0 < x ∧ x ∉ terms k ∧ 1 < Nat.gcd x g}
  have h : 2 ≤ g := hg
  change sInf choices ∈ choices
  apply Nat.sInf_mem
  refine ⟨g * ((terms k).sum + 1), Nat.mul_pos (by omega) (by omega), ?_, ?_⟩
  · intro hm
    have := mem_le_sum _ _ hm
    have hb := Nat.mul_le_mul_right ((terms k).sum + 1) (by omega : 1 ≤ g)
    omega
  · rw [Nat.gcd_eq_right (Dvd.intro _ rfl)]
    omega

lemma value_ge_two (k : ℕ) : 2 ≤ a (k+1) := by
  induction k with
  | zero => rw [at_index]; decide
  | succ k ih =>
    obtain ⟨hpos, _, hg⟩ := next_mem k ih
    change 2 ≤ a (k+2)
    by_contra! h
    have he : a (k+2) = 1 := by omega
    rw [he, Nat.gcd_one_left] at hg
    omega

lemma value_mem (k : ℕ) : a (k+1) ∈ terms k := by
  rw [at_index]
  cases k with
  | zero => simp [terms]
  | succ k => simp [terms]

lemma adjacent_ne (k : ℕ) : a (k+2) ≠ a (k+1) := by
  intro h
  apply (next_mem k (value_ge_two k)).2.1
  rw [h]
  exact value_mem k

lemma product_bound {u v : ℕ} (hu : 2 ≤ u) (hv : 2 ≤ v) :
    2 * (u + v) ≤ u*v + 4 := by
  obtain ⟨i, rfl⟩ : ∃ i, u = i+2 := ⟨u-2, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, v = j+2 := ⟨v-2, by omega⟩
  nlinarith [Nat.zero_le (i*j)]

lemma parts_bound : ∀ l : List ℕ, (∀ q ∈ l, 2 ≤ q) → l.sum ≤ l.prod
  | [], _ => by simp
  | [q], _ => by simp
  | q :: r :: t, h => by
    have hq := h q (by simp)
    have hr := h r (by simp)
    have hs := parts_bound (r :: t) (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have ht : 2 ≤ (r :: t).sum := by simp only [List.sum_cons]; omega
    have hb := product_bound hq (le_trans ht hs)
    change q + (r :: t).sum ≤ q * (r :: t).prod
    omega

lemma guide_le {x : ℕ} (hx : x ≠ 0) : sopfr x ≤ x := by
  have h := parts_bound x.primeFactorsList
    (fun p hp => ((Nat.mem_primeFactorsList hx).mp hp).1.two_le)
  simpa [sopfr, Nat.prod_primeFactorsList hx] using h

lemma composite_bound {x : ℕ} (hx : 2 ≤ x) (hn : ¬ x.Prime) :
    2 * sopfr x ≤ x + 4 := by
  let u := x.minFac
  have hu : u.Prime := Nat.minFac_prime (by omega)
  obtain ⟨v, hprod⟩ : u ∣ x := Nat.minFac_dvd x
  have hv : 2 ≤ v := by
    by_contra! h
    rcases (by omega : v = 0 ∨ v = 1) with hz | ho
    · rw [hz, Nat.mul_zero] at hprod
      omega
    · have heq : x = u := by simpa [ho] using hprod
      exact hn (heq.symm ▸ hu)
  have hu0 := hu.ne_zero
  have hv0 : v ≠ 0 := by omega
  have hb := product_bound hu.two_le hv
  have h₁ := guide_le hu0
  have h₂ := guide_le hv0
  have hadd : sopfr x = sopfr u + sopfr v := by
    unfold sopfr
    rw [hprod, (Nat.perm_primeFactorsList_mul hu0 hv0).sum_eq, List.sum_append]
  omega

lemma prime_guide {p : ℕ} (hp : p.Prime) : sopfr p = p := by
  simp [sopfr, Nat.primeFactorsList_prime hp]

lemma prime_of_gcd {p x : ℕ} (hp : p.Prime) (h : 1 < Nat.gcd p x) : p ∣ x := by
  obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd p x ≠ 1)
  have he := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hd.trans (Nat.gcd_dvd_left _ _))
  exact he ▸ hd.trans (Nat.gcd_dvd_right _ _)

lemma neighbors (k p : ℕ) (hp : p.Prime) (he : a (k+2) = p) :
    ¬ (a (k+1)).Prime ∧ 2*p ≤ a (k+1) + 4 ∧ 2*p ≤ a (k+3) := by
  have hg := (next_mem k (value_ge_two k)).2.2
  rw [he] at hg
  have hdiv := prime_of_gcd hp hg
  have hn : ¬ (a (k+1)).Prime := by
    intro hq
    rw [prime_guide hq] at hdiv
    have h := (Nat.prime_dvd_prime_iff_eq hp hq).mp hdiv
    exact adjacent_ne k (he.trans h)
  have hs := guide_ge_two (value_ge_two k)
  have hle := Nat.le_of_dvd (by omega : 0 < sopfr (a (k+1))) hdiv
  have hprev := composite_bound (value_ge_two k) hn
  have hg' := (next_mem (k+1) (value_ge_two _)).2.2
  rw [he, prime_guide hp, Nat.gcd_comm] at hg'
  obtain ⟨v, hv⟩ := prime_of_gcd hp hg'
  have hv2 : 2 ≤ v := by
    have hne := adjacent_ne (k+1)
    have hpositive := value_ge_two (k+2)
    by_contra! h
    interval_cases v <;> simp_all
  refine ⟨hn, by omega, ?_⟩
  calc
    2*p = p*2 := Nat.mul_comm _ _
    _ ≤ p*v := Nat.mul_le_mul_left p hv2
    _ = _ := hv.symm

theorem main : H1 → H2 → OMA.R_oeis_a367711_R1.H2 := by
  intro composite primes n hn fixed
  by_cases hp : n.Prime
  · have hn2 := hp.two_le
    obtain ⟨k, hk⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
    have hbk : a (k+2) = n := by simpa only [← hk] using fixed
    obtain ⟨hprev, hlo, hhi⟩ := neighbors k n hp hbk
    have hcase := primes n hp
    rw [hk, show k+2-1 = k+1 by omega] at hcase
    rw [hk] at hlo hhi
    rcases hcase with hq | hq | hq
    · exact False.elim (hprev hq)
    · exact False.elim ((not_lt_of_ge hlo) hq)
    · exact False.elim ((not_lt_of_ge hhi) hq)
  · exact composite n hn hp fixed

end OMA.R_oeis_a367711_R1_H2_R1
