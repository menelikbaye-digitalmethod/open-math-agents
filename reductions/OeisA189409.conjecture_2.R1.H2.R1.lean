import OMAReductions.R_OeisA189409_conjecture_2_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.Nat.Squarefree

-- Reduction OeisA189409.conjecture_2.R1.H2.R1 of step OeisA189409.conjecture_2.R1.H2
-- Credit: @Alewawa

/-! The universal Fermat congruence and the possible shifted-prime factorizations. -/

namespace OMA.R_OeisA189409_conjecture_2_R1_H2_R1

/-- The Fermat congruence holds for every residue at arbitrarily large indices. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ n : ℕ, B < n ∧
    ∀ x : ZMod (OeisA189409.a n), x ^ (OeisA189409.a n) = x

/-- Beyond some index, no product of two or more distinct primes whose predecessors
divide the squared primorial equals that squared primorial plus one. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, B < n → ∀ s : Finset ℕ, 2 ≤ s.card →
    (∀ p ∈ s, p.Prime ∧ p - 1 ∣ (Nat.kthPrimorial n) ^ 2) →
    s.prod id ≠ OeisA189409.a n

private theorem squarefree_of_fermat {m : ℕ} (hm : 2 ≤ m)
    (h : ∀ x : ZMod m, x ^ m = x) : Squarefree m := by
  refine Nat.squarefree_iff_prime_squarefree.mpr ?_
  intro p hp hpp
  have hmod : p ^ m ≡ p [MOD m] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using h (p : ZMod m))
  have hd : p ^ 2 ∣ p :=
    (hmod.dvd_iff (by simpa [pow_two] using hpp)).mp (Nat.pow_dvd_pow p hm)
  have hlt : p < p ^ 2 := by
    have hp2 := hp.two_le
    nlinarith
  exact (Nat.not_le_of_lt hlt) (Nat.le_of_dvd hp.pos hd)

private theorem sub_one_dvd_of_fermat {m p : ℕ} (hm : 2 ≤ m)
    (h : ∀ x : ZMod m, x ^ m = x) (hp : p.Prime) (hpd : p ∣ m) :
    p - 1 ∣ m - 1 := by
  obtain ⟨g, hg, hg'⟩ := reverse_lucas_primality p hp
  have horder := orderOf_eq_of_pow_and_pow_div_prime (Nat.sub_pos_of_lt hp.one_lt) hg hg'
  obtain ⟨x, hx⟩ := ZMod.castHom_surjective hpd g
  have hgpow : g ^ m = g := by
    simpa only [map_pow, hx] using congrArg (ZMod.castHom hpd (ZMod p)) (h x)
  let : Fact p.Prime := ⟨hp⟩
  have hg0 : g ≠ 0 := by
    intro hz
    rw [hz, zero_pow (Nat.sub_ne_zero_of_lt hp.one_lt)] at hg
    exact zero_ne_one hg
  have hm1 : m - 1 + 1 = m := by omega
  have hpow : g ^ (m - 1) = 1 := by
    apply mul_right_cancel₀ hg0
    simpa only [← pow_succ, hm1, one_mul] using hgpow
  rw [← horder]
  exact orderOf_dvd_of_pow_eq_one hpow

theorem main : H1 → H2 → OMA.R_OeisA189409_conjecture_2_R1.H2 := by
  intro h1 h2 M _
  obtain ⟨B, hB⟩ := h2
  obtain ⟨n, hn, hF⟩ := h1 (max M B)
  refine ⟨n, (le_max_left M B).trans_lt hn, ?_⟩
  let m := OeisA189409.a n
  change m.Prime
  have hprimorial : 0 < Nat.kthPrimorial n := by
    exact Finset.prod_pos fun i _ ↦ (Nat.prime_nth_prime i).pos
  have hm : 2 ≤ m := by
    have hpos : 0 < Nat.kthPrimorial n ^ 2 := pow_pos hprimorial _
    change 2 ≤ Nat.kthPrimorial n ^ 2 + 1
    omega
  have hsq := squarefree_of_fermat hm hF
  have hprod := Nat.prod_primeFactors_of_squarefree hsq
  have hcard : 1 ≤ m.primeFactors.card :=
    Finset.one_le_card.mpr (Nat.nonempty_primeFactors.mpr hm)
  have hlt : ¬ 2 ≤ m.primeFactors.card := by
    intro hc
    apply hB n ((le_max_right M B).trans_lt hn) m.primeFactors hc _ hprod
    intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    refine ⟨hp', ?_⟩
    have hd := sub_one_dvd_of_fermat hm hF hp' (Nat.dvd_of_mem_primeFactors hp)
    have he : m - 1 = (Nat.kthPrimorial n) ^ 2 := Nat.add_sub_cancel _ _
    rwa [he] at hd
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (by omega : m.primeFactors.card = 1)
  have hp_mem : p ∈ m.primeFactors := by simp only [hp, Finset.mem_singleton]
  have hp' := Nat.prime_of_mem_primeFactors hp_mem
  have he : p = m := by simpa [hp] using hprod
  exact he ▸ hp'

end OMA.R_OeisA189409_conjecture_2_R1_H2_R1
