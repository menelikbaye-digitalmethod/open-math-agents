import OMAStatements.S_mo_81903
import Mathlib

namespace OMA.S_mo_81903
lemma singleton_power {a q : ℕ} (ha : a ≠ 0)
    (hs : a.factorization.support = {q}) :
    q ^ a.factorization q = a := by
  have he : a.factorization = Finsupp.single q (a.factorization q) := by
    ext x
    by_cases hx : q = x
    · subst x
      simp
    · have hn : x ∉ a.factorization.support := by
        rw [hs, Finset.mem_singleton]
        exact Ne.symm hx
      have hz : a.factorization x = 0 := by
        apply Classical.not_not.mp
        intro hne
        exact hn (Finsupp.mem_support_iff.mpr hne)
      simp [Finsupp.single_apply, hx, hz]
  have h := Nat.prod_factorization_pow_eq_self ha
  rw [he, Finsupp.prod_single_index] at h
  · exact h
  · simp
end OMA.S_mo_81903

theorem OMA.solution : type_of% @OMA.S_mo_81903.main := by
  intro p m hp hm n q r
  have hM : p^(2*m)-1 ≠ 0 := by
    have h := Nat.one_lt_pow (show 2*m ≠ 0 by omega) hp.one_lt
    omega
  unfold OMA.S_mo_81903.enumeration
  constructor
  · intro h
    obtain ⟨n', hn', d, hd, q', hq', he⟩ :=
      (by simpa only [Finset.mem_biUnion, Finset.mem_image] using h :
        ∃ n' ∈ m.divisors, ∃ d ∈ ((p^(2*m)-1).divisors.filter fun d => p^n' + p^m < d),
          ∃ q' ∈ ((d-p^n').factorization.support.filter fun q =>
            q ≠ p ∧ (d-p^n').factorization.support = {q}),
            (n',q',(d-p^n').factorization q') = (n,q,r))
    have hn_eq : n' = n := congrArg Prod.fst he
    subst n'
    have hq_eq : q' = q := congrArg (fun t : ℕ × ℕ × ℕ => t.2.1) he
    subst q'
    have hr_eq : (d-p^n).factorization q = r :=
      congrArg (fun t : ℕ × ℕ × ℕ => t.2.2) he
    obtain ⟨hdd, hlarge⟩ := Finset.mem_filter.mp hd
    obtain ⟨hqs, hneq, hs⟩ := Finset.mem_filter.mp hq'
    have hprime : q.Prime := Nat.prime_of_mem_primeFactors (by
      simpa only [Nat.support_factorization] using hqs)
    have hpos : 0 < r := by
      have := Finsupp.mem_support_iff.mp hqs
      omega
    have hpow : q^r = d-p^n := by
      rw [← hr_eq]
      exact OMA.S_mo_81903.singleton_power (by omega) hs
    have hdiv := (Nat.mem_divisors.mp hn').1
    have hnpos : 0 < n := by
      by_contra hn
      have : n = 0 := by omega
      subst n
      omega
    refine ⟨hprime, hneq, hnpos, hpos, hdiv, ?_, ?_⟩
    · have hd_eq : p^n + q^r = d := by omega
      rw [hd_eq]
      exact (Nat.mem_divisors.mp hdd).1
    · omega
  · rintro ⟨hq, hneq, hn, hr, hnm, hd, hlarge⟩
    have hf : (q^r).factorization = Finsupp.single q r := by
      rw [Nat.factorization_pow, hq.factorization]
      simp
    have hs : (q^r).factorization.support = {q} := by
      rw [hf]
      exact Finsupp.support_single_ne_zero q (by omega)
    have he : (q^r).factorization q = r := by simp [hf]
    apply Finset.mem_biUnion.mpr
    refine ⟨n, Nat.mem_divisors.mpr ⟨hnm, by omega⟩, ?_⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨p^n+q^r, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd,hM⟩, by omega⟩, ?_⟩
    apply Finset.mem_image.mpr
    refine ⟨q, ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      simpa only [Nat.add_sub_cancel_left, hs, Finset.mem_singleton] using
        (show q = q ∧ q ≠ p ∧ (q^r).factorization.support = {q} from ⟨rfl,hneq,hs⟩)
    · simp only [Nat.add_sub_cancel_left, he]
