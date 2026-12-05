import OMAStatements.S_oeis_a306826
import Mathlib.NumberTheory.FermatPsp
import Mathlib.NumberTheory.PrimesCongruentOne

namespace OMA.R_oeis_a306826_R1

open OMA.S_oeis_a306826

/-- Beat each coprime pseudoprime passing the previous term's order test. -/
def H1 : Prop := ∀ n k : ℕ, let p := a n
  p.Prime → Odd p → p < k → Nat.FermatPsp k 2 → p.Coprime k →
  orderOf (2 : ZMod p) ∣ k-1 →
  ∃ q : ℕ, q.Prime ∧ p < q ∧ q < k ∧ orderOf (2 : ZMod p) ∣ q-1

/-- The noncoprime competition occurs only at Wieferich previous primes. -/
def H2 : Prop := ∀ n k : ℕ, let p := a n
  p.Prime → Odd p → p < k → Nat.FermatPsp k 2 → p ∣ k →
  2^(p-1) ≡ 1 [MOD p^2] → orderOf (2 : ZMod (p*k)) ∣ k-1 →
  ∃ q : ℕ, q.Prime ∧ p < q ∧ q < k ∧ orderOf (2 : ZMod p) ∣ q-1

lemma order_test (m e : ℕ) :
    orderOf (2 : ZMod m) ∣ e ↔ 2^e ≡ 1 [MOD m] := by
  rw [orderOf_dvd_iff_pow_eq_one, ← ZMod.natCast_eq_natCast_iff]
  simp

lemma prime_candidate {s q : ℕ} (hs : 0<s) (hq : q.Prime) (lt : s<q)
    (odd : Odd q) (ord : orderOf (2 : ZMod s) ∣ q-1) :
    2^(q-1) ≡ 1 [MOD s*q] := by
  have cop : s.Coprime q := (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hs lt)).symm
  apply (Nat.modEq_and_modEq_iff_modEq_mul cop).mp
  refine ⟨(order_test _ _).mp ord,?_⟩
  simpa [Nat.totient_prime hq] using Nat.ModEq.pow_totient odd.coprime_two_left

lemma admissible_prime {s : ℕ} (odd : Odd s) :
    ∃ q : ℕ, q.Prime ∧ s<q ∧ 2^(q-1) ≡ 1 [MOD s*q] := by
  have pos := odd.pos
  obtain ⟨q,hq,hgt,hmod⟩ := Nat.exists_prime_gt_modEq_one (max s 2)
    ((Nat.totient_pos.mpr pos).ne')
  have lt : s < q := lt_of_le_of_lt (le_max_left _ _) hgt
  have big : 2 < q := lt_of_le_of_lt (le_max_right _ _) hgt
  apply Exists.intro q
  refine ⟨hq,lt,prime_candidate pos hq lt (hq.odd_of_ne_two (by omega)) ?_⟩
  have hord := (order_test s (Nat.totient s)).mpr (Nat.ModEq.pow_totient odd.coprime_two_left)
  exact hord.trans ((Nat.modEq_iff_dvd' (by omega : 1 ≤ q)).mp hmod.symm)

lemma next_spec {n : ℕ} (odd : Odd (a n)) :
    a n < a (n+1) ∧ 2^(a (n+1)-1) ≡ 1 [MOD a n*a (n+1)] := by
  obtain ⟨q,_,h₁,h₂⟩ := admissible_prime odd
  exact Nat.sInf_mem (s := {k : ℕ | a n < k ∧ 2^(k-1) ≡ 1 [MOD a n*k]}) ⟨q,h₁,h₂⟩

lemma odd_terms (n : ℕ) : Odd (a n) := by
  induction n with
  | zero => exact ⟨0,rfl⟩
  | succ n ih =>
    obtain ⟨lt,h⟩ := next_spec ih
    have hp := (Nat.probablePrime_iff_modEq (a (n+1)) (by decide : 1≤2)).mpr
      (h.of_dvd (dvd_mul_left _ _))
    exact Nat.coprime_two_right.mp (Nat.coprime_of_probablePrime hp (by omega) (by decide))

lemma least_le {n q : ℕ} (lt : a n < q) (h : 2^(q-1) ≡ 1 [MOD a n*q]) : a (n+1) ≤ q :=
  Nat.sInf_le (s := {k : ℕ | a n < k ∧ 2^(k-1) ≡ 1 [MOD a n*k]}) ⟨lt,h⟩

lemma first_term : a 1 = 3 := by
  have lo := (next_spec (odd_terms 0)).1
  change 1 < a 1 at lo
  have hi := least_le (n := 0) (q := 3) (by decide) (by decide)
  change a 1 ≤ 3 at hi
  obtain ⟨t,ht⟩ := odd_terms 1
  omega

lemma wieferich {p k : ℕ} (hp : p.Prime) (odd : Odd p) (lt : p<k) (div : p∣k)
    (h : 2^(k-1) ≡ 1 [MOD p*k]) : 2^(p-1) ≡ 1 [MOD p^2] := by
  let m := orderOf (2 : ZMod (p^2))
  have hsq : p^2 ∣ p*k := by simpa [pow_two] using Nat.mul_dvd_mul_left p div
  have dk : m ∣ k-1 := (order_test _ _).mpr (h.of_dvd hsq)
  have dp : m ∣ p*(p-1) := by
    have ht := Nat.ModEq.pow_totient (odd.coprime_two_left.pow_right 2)
    have := (order_test _ _).mpr ht
    simpa [Nat.totient_prime_pow_succ hp] using this
  have co : (k-1).Coprime k := (Nat.coprime_self_sub_left (by omega : 1≤k)).mpr (by simp)
  have cop : m.Coprime p := Nat.Coprime.of_dvd dk div co
  exact (order_test _ _).mp (cop.dvd_of_dvd_mul_left dp)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a306826.main := by
  intro hc hw n pos
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  induction i with
  | zero => rw [first_term]; decide
  | succ i ih =>
    let p := a (i+1)
    let k := a ((i+1)+1)
    have hp : p.Prime := ih (by omega)
    have odd : Odd p := odd_terms _
    obtain ⟨lt,cong⟩ := next_spec odd
    change p<k at lt
    change 2^(k-1) ≡ 1 [MOD p*k] at cong
    by_contra composite
    have psp : Nat.FermatPsp k 2 := ⟨(Nat.probablePrime_iff_modEq _ (by decide)).mpr
      (cong.of_dvd (dvd_mul_left _ _)),composite,by have := hp.two_le; omega⟩
    obtain ⟨q,hq,pq,qk,ord⟩ : ∃ q : ℕ, q.Prime ∧ p<q ∧ q<k ∧ orderOf (2 : ZMod p) ∣ q-1 := by
      by_cases div : p∣k
      · exact hw (i+1) k hp odd lt psp div (wieferich hp odd lt div cong) ((order_test _ _).mpr cong)
      · exact hc (i+1) k hp odd lt psp (hp.coprime_iff_not_dvd.mpr div)
          ((order_test _ _).mpr (cong.of_dvd (dvd_mul_right _ _)))
    have oq := hq.odd_of_ne_two (by have := hp.two_le; omega)
    have : k≤q := least_le pq (prime_candidate hp.pos hq pq oq ord)
    omega

end OMA.R_oeis_a306826_R1
