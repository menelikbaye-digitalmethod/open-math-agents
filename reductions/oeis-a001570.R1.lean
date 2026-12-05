import OMAStatements.S_oeis_a001570
import Mathlib.Data.Nat.Factorization.Basic

/-!
The centered hexagonal square equation gives (2k−1)(2k+1) = 3(2n+1)^2
with coprime factors. Removing 3 leaves each factor a square. The upper
factor cannot be the square by its residue modulo 8, since k is odd.
The two hypotheses work directly with the remaining simultaneous squares.
-/

namespace OMA.R_oeis_a001570_R1

open OMA.S_oeis_a001570

private theorem squareLeft {a b v : ℕ} (ha : a ≠ 0) (h : a.Coprime b) (he : a*b=v^2) :
    ∃ u, a=u^2 := by
  let f := a.factorization.mapRange (· / 2) (Nat.zero_div 2)
  let u := f.prod (· ^ ·)
  refine ⟨u, Nat.eq_of_factorization_eq ha (by simp [u,f]) ?_⟩
  intro p
  have hs (q : ℕ) (hq : q ∈ f.support) : q.Prime :=
    Nat.prime_of_mem_primeFactors (Finsupp.support_mapRange hq)
  rw [Nat.factorization_pow, show u = f.prod (· ^ ·) from rfl,
    Nat.prod_pow_factorization_eq_self hs]
  have hd : 2 ∣ a.factorization p := by
    by_cases hz : a.factorization p=0
    · simp [hz]
    · have hf := congrArg (fun n : ℕ => n.factorization p) he
      rw [Nat.factorization_mul_of_coprime h, Finsupp.add_apply, Nat.factorization_pow] at hf
      have hdA : p ∣ a := by
        by_contra! hh
        exact hz (Nat.factorization_eq_zero_of_not_dvd hh)
      have hdB : ¬ p ∣ b := by
        intro hdB
        have := Nat.dvd_gcd hdA hdB
        rw [h.gcd_eq_one] at this
        have hh := Nat.dvd_one.mp this
        simp [hh] at hz
      rw [Nat.factorization_eq_zero_of_not_dvd hdB, add_zero] at hf
      exact ⟨v.factorization p,hf⟩
  simpa [f, Nat.mul_div_cancel' hd]

private theorem notUpperSquare (k u : ℕ) (hk : k%2=1) : 2*k+1≠u^2 := by
  intro h
  have hmod := Nat.pow_mod u 2 8
  have hsmall : ∀ r < 8, r^2%8=0 ∨ r^2%8=1 ∨ r^2%8=4 := by decide +kernel
  have hclasses := hsmall (u%8) (by omega)
  rw [← hmod, ← h] at hclasses
  omega

private theorem factors {k n : ℕ} (hk : 0 < k) (he : k^2=3*n*(n+1)+1) :
    ∃ u v : ℕ, 2*k-1=u^2 ∧ 2*k+1=3*v^2 := by
  have hkodd : k%2=1 := by
    have hn := Nat.mod_two_eq_zero_or_one n
    have h1 := Nat.mul_mod n (n+1) 2
    have h2 := Nat.pow_mod k 2 2
    have ht : n*(n+1)%2=0 := by
      rw [h1]
      rcases hn with h | h
      · simp [h]
      · have h' : (n+1)%2=0 := by omega
        simp [h']
    have h3 : (3*n*(n+1)+1)%2=1 := by
      rw [mul_assoc, Nat.add_mod, Nat.mul_mod, ht]
    rw [he, h3] at h2
    by_contra! hh
    have hl : k%2=0 := by omega
    simp [hl] at h2
  have hmul : (2*k-1)*(2*k+1)=3*(2*n+1)^2 := by
    have hsub : 2*k = (2*k-1)+1 := by omega
    nlinarith
  have hc : (2*k-1).Coprime (2*k+1) := by
    apply Nat.coprime_of_dvd
    intro p hp ha hb
    have hd := Nat.dvd_sub hb ha
    rw [show 2*k+1-(2*k-1)=2 by omega] at hd
    have hp2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd
    subst p
    omega
  have h3d : 3 ∣ (2*k-1)*(2*k+1) := hmul ▸ dvd_mul_right 3 _
  rcases (show Nat.Prime 3 by decide).dvd_mul.mp h3d with h | h
  · obtain ⟨s,hs⟩ := h
    have hh : (2*k+1)*s=(2*n+1)^2 := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
      rw [← hmul,hs]
      ring
    obtain ⟨u,hu⟩ := squareLeft (by omega) (hc.coprime_dvd_left
      (show s ∣ 2*k-1 from ⟨3,hs.trans (mul_comm _ _)⟩)).symm hh
    exact (notUpperSquare k u hkodd hu).elim
  · obtain ⟨s,hs⟩ := h
    have hh : (2*k-1)*s=(2*n+1)^2 := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
      rw [← hmul,hs]
      ring
    have hcs := hc.coprime_dvd_right (show s ∣ 2*k+1 from ⟨3,hs.trans (mul_comm _ _)⟩)
    obtain ⟨u,hu⟩ := squareLeft (by omega) hcs hh
    have hs0 : s≠0 := by intro hh; simp [hh] at hs
    obtain ⟨v,hv⟩ := squareLeft hs0 hcs.symm (by rw [mul_comm]; exact hh)
    exact ⟨u,v,hu,hs.trans (congrArg (3*·) hv)⟩

def H1 : Prop :=
  ∀ a b u v : ℕ, 1 < a → 2 ≤ b → Even b →
    2*a^b-1=u^2 → 2*a^b+1=3*v^2 → False

def H2 : Prop :=
  ∀ a b u v : ℕ, 1 < a → 2 ≤ b → Odd b →
    2*a^b-1=u^2 → 2*a^b+1=3*v^2 → False

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a001570.main := by
  intro h1 h2 k hk ⟨n,he⟩ ⟨a,b,hb,hpow⟩
  by_contra! hk1
  have ha : 1 < a := by
    by_contra! h
    have hh : a=0 ∨ a=1 := by omega
    rcases hh with rfl | rfl
    · simp [zero_pow (by omega : b≠0)] at hpow
      omega
    · simp at hpow
      exact hk1 hpow
  obtain ⟨u,v,hu,hv⟩ := factors hk he
  rw [hpow] at hu hv
  rcases Nat.even_or_odd b with hh | hh
  · exact h1 a b u v ha hb hh hu hv
  · exact h2 a b u v ha hb hh hu hv

end OMA.R_oeis_a001570_R1
