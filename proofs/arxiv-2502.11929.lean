import OMAStatements.S_arxiv_2502_11929
import Mathlib

/-!
Proof (Lemma 4.1 and Theorem 4.2 of the paper). Let p ≡ 3 (mod 8) be prime. Then 2 is not a
square mod p, so the set {−1, 0, 1} ⊂ 𝔽_p is the full backward orbit of 0 under x ↦ x² − 1:
if x ∉ {−1, 0, 1} then x² − 1 ∉ {−1, 0, 1}. For primes q < p with q ≡ 3 (mod 8) we have
1 < q < p − 1, so the orbit of q never meets 0 mod p and p ∉ P(q), while p ∈ P(p). Hence
p ↦ P(p) is injective on the primes ≡ 3 (mod 8), which are infinite by Dirichlet's theorem.
-/

namespace OMA.Proof_arxiv_2502_11929

open OMA.S_arxiv_2502_11929

theorem orbit_succ (n k : ℕ) : orbit n (k + 1) = orbit n k ^ 2 - 1 := by
  unfold orbit
  rw [Function.iterate_succ_apply']

/-- The orbit of `q` avoids `{-1, 0, 1}` modulo `p` and stays at least `2`. -/
theorem avoid {p q : ℕ} (hp : p.Prime) (hp8 : p % 8 = 3) (hq3 : 3 ≤ q) (hqp : q < p)
    (hq8 : q % 8 = 3) : ∀ k, 2 ≤ orbit q k ∧ (orbit q k : ZMod p) ≠ 0 ∧
      (orbit q k : ZMod p) ≠ 1 ∧ (orbit q k : ZMod p) ≠ -1 := by
  have := Fact.mk hp
  intro k
  induction k with
  | zero =>
    simp only [orbit, Function.iterate_zero, id]
    refine ⟨by omega, ?_, ?_, ?_⟩
    · intro h
      rw [ZMod.natCast_eq_zero_iff] at h
      exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
    · intro h
      have h' : ((q : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h
      rw [ZMod.natCast_eq_natCast_iff'] at h'
      rw [Nat.mod_eq_of_lt hqp, Nat.mod_eq_of_lt (by omega)] at h'
      omega
    · intro h
      have h' : ((q + 1 : ℕ) : ZMod p) = 0 := by push_cast; rw [h]; ring
      rw [ZMod.natCast_eq_zero_iff] at h'
      have hle := Nat.le_of_dvd (by omega) h'
      have : q + 1 = p := by
        obtain ⟨c, hc⟩ := h'
        rcases c with _ | _ | c
        · omega
        · omega
        · nlinarith
      omega
  | succ k ih =>
    obtain ⟨h2, h0, h1, hm1⟩ := ih
    rw [orbit_succ]
    have hx1 : 1 ≤ orbit q k ^ 2 := Nat.one_le_pow _ _ (by omega)
    have hcast : ((orbit q k ^ 2 - 1 : ℕ) : ZMod p) = (orbit q k : ZMod p) ^ 2 - 1 := by
      rw [Nat.cast_sub hx1]; push_cast; ring
    rw [hcast]
    set X : ZMod p := (orbit q k : ZMod p)
    refine ⟨?_, ?_, ?_, ?_⟩
    · have : 4 ≤ orbit q k ^ 2 := by nlinarith
      omega
    · intro h
      have : (X - 1) * (X + 1) = 0 := by rw [← h]; ring
      rcases mul_eq_zero.1 this with h' | h'
      · exact h1 (sub_eq_zero.1 h')
      · exact hm1 (eq_neg_of_add_eq_zero_left h')
    · intro h
      have hsq : IsSquare (2 : ZMod p) := ⟨X, by rw [← sq]; linear_combination -h⟩
      rw [ZMod.exists_sq_eq_two_iff (by omega)] at hsq
      omega
    · intro h
      have : X ^ 2 = 0 := by linear_combination h
      exact h0 (pow_eq_zero_iff (by norm_num) |>.1 this)

theorem not_mem {p q : ℕ} (hp : p.Prime) (hp8 : p % 8 = 3) (hq3 : 3 ≤ q) (hqp : q < p)
    (hq8 : q % 8 = 3) : p ∉ primeSet q := by
  rintro ⟨-, k, hk⟩
  obtain ⟨-, h0, -, -⟩ := avoid hp hp8 hq3 hqp hq8 k
  exact h0 ((ZMod.natCast_eq_zero_iff _ _).2 hk)

theorem self_mem {p : ℕ} (hp : p.Prime) : p ∈ primeSet p := ⟨hp, 0, by simp [orbit]⟩

theorem main_proof : (primeSet '' {n : ℕ | 2 ≤ n}).Infinite := by
  set A : Set ℕ := {p | p.Prime ∧ p ≡ 3 [MOD 8]} with hA
  have hAinf : A.Infinite := Nat.infinite_setOfPred_prime_and_modEq (by norm_num) (by norm_num)
  have hinj : Set.InjOn primeSet A := by
    intro p hp q hq hpq
    obtain ⟨hpp, hp8⟩ := hp
    obtain ⟨hqp, hq8⟩ := hq
    unfold Nat.ModEq at hp8 hq8
    norm_num at hp8 hq8
    have hp3 : 3 ≤ p := by have := hpp.two_le; omega
    have hq3 : 3 ≤ q := by have := hqp.two_le; omega
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact not_mem hqp hq8 hp3 h hp8 (hpq ▸ self_mem hqp)
    · exact not_mem hpp hp8 hq3 h hq8 (hpq.symm ▸ self_mem hpp)
  refine (hAinf.image hinj).mono (Set.image_mono ?_)
  intro p hp
  exact hp.1.two_le

end OMA.Proof_arxiv_2502_11929

open OMA.Proof_arxiv_2502_11929 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2502_11929.main := main_proof
