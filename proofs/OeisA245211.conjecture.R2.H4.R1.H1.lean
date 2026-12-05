import OMAReductions.R_OeisA245211_conjecture_R2_H4_R1
import Mathlib

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma ArithmeticFunction.zeta

/-! `G(n) = Σ_{d ∣ n} d τ(d)` is multiplicative with `G(p^e) ≡ 1 (mod p)`. -/

noncomputable def OMA.A245211.G : ArithmeticFunction ℕ := (ArithmeticFunction.id.pmul (σ 0)) * ζ

lemma OMA.A245211.G_apply (n : ℕ) : OMA.A245211.G n = ∑ d ∈ n.divisors, d * d.divisors.card := by
  unfold OMA.A245211.G
  rw [← natCoe_nat ζ, coe_mul_zeta_apply]
  simp [pmul_apply, id_apply, sigma_zero_apply]

lemma OMA.A245211.G_mult : OMA.A245211.G.IsMultiplicative :=
  (isMultiplicative_id.pmul isMultiplicative_sigma).mul isMultiplicative_zeta

lemma OMA.A245211.G_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∃ X, OMA.A245211.G (p ^ e) = 1 + p * X := by
  rw [OMA.A245211.G_apply, Nat.divisors_prime_pow hp, Finset.sum_map, Finset.sum_range_succ']
  refine ⟨∑ i ∈ range e, p ^ i * (i + 2), ?_⟩
  simp only [Function.Embedding.coeFn_mk, pow_zero, Nat.divisors_one, Finset.card_singleton,
    one_mul]
  rw [Finset.mul_sum, add_comm]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← sigma_zero_apply, sigma_zero_apply_prime_pow hp, pow_succ]
  ring

theorem OMA.solution : OMA.R_OeisA245211_conjecture_R2_H4_R1.H1 := by
  intro n p hn _ hp hpn hnd ha
  set m := n / p ^ n.factorization p with hm
  have hcop : Nat.Coprime (p ^ n.factorization p) m :=
    (Nat.coprime_ordCompl hp hn.ne').pow_left _
  have hsplit : p ^ n.factorization p * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
  obtain ⟨X, hX⟩ := OMA.A245211.G_prime_pow hp (n.factorization p)
  have hG : OMA.A245211.G n = OMA.A245211.G m + p * (X * OMA.A245211.G m) := by
    rw [← hsplit, OMA.A245211.G_mult.map_mul_of_coprime hcop, hX]
    ring
  have hGn : OMA.A245211.G n = n * (1 + n.divisors.card) := by
    rw [OMA.A245211.G_apply, ← Nat.insert_self_properDivisors hn.ne',
      Finset.sum_insert Nat.self_notMem_properDivisors, Nat.insert_self_properDivisors hn.ne']
    unfold OeisA245211.a at ha
    rw [ha]
    ring
  have h1 : p ∣ OMA.A245211.G n := by rw [hGn]; exact Dvd.dvd.mul_right hpn _
  rw [hG] at h1
  have h2 : p ∣ OMA.A245211.G m := (Nat.dvd_add_left (Dvd.intro _ rfl)).mp h1
  rw [OMA.A245211.G_apply] at h2
  exact hnd h2
