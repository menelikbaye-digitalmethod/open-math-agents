import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H2_R3
import Mathlib

/-!
# Erdos1052.erdos_1052.R2.H2.R2.H2.R2.H2.R3.H1

Shortened from the previously accepted proof by removing declarations it does not use.
-/

namespace Scratch1052R2H2

open scoped BigOperators

private lemma two_mul_dvd_of_odd_prime_pair {q p r : ℕ}
    (hq : q.Prime) (hq3 : 3 ≤ q) (hp : p.Prime) (hr : r.Prime)
    (hp3 : 3 ≤ p) (hr3 : 3 ≤ r) (hdiv : p * r ∣ 1 + q) :
    2 * (p * r) ∣ 1 + q := by
  have hqodd : Odd q := hq.odd_of_ne_two (by omega)
  have h2q : 2 ∣ 1 + q := by
    rcases hqodd with ⟨k, rfl⟩
    exact ⟨k + 1, by omega⟩
  have hcp : Nat.Coprime 2 p := (Nat.prime_two.coprime_iff_not_dvd).mpr fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h
    omega
  have hcr : Nat.Coprime 2 r := (Nat.prime_two.coprime_iff_not_dvd).mpr fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp h
    omega
  exact (hcp.mul_right hcr).mul_dvd_of_dvd_of_dvd h2q hdiv

private lemma edge_halving {S : Finset ℕ} {a c x y : ℕ}
    (hsub : S ⊆ Finset.Icc 3 (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)))
    (hS : ∀ s ∈ S, s.Prime ∧ ¬ s ∣ 2 ^ a * c)
    (hx : x ∈ S) (hy : y ∈ S) (hdvd : y ∣ 1 + x) :
    2 * y ≤ 1 + x ∧ y < x := by
  have hx3 : 3 ≤ x := (Finset.mem_Icc.mp (hsub hx)).1
  have hy3 : 3 ≤ y := (Finset.mem_Icc.mp (hsub hy)).1
  have hxodd : Odd x := (hS x hx).1.odd_of_ne_two (by omega)
  have h2x : 2 ∣ 1 + x := by
    rcases hxodd with ⟨k, rfl⟩
    exact ⟨k + 1, by omega⟩
  have hcy : Nat.Coprime 2 y := (Nat.prime_two.coprime_iff_not_dvd).mpr fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (hS y hy).1).mp h
    omega
  have h2y : 2 * y ∣ 1 + x := hcy.mul_dvd_of_dvd_of_dvd h2x hdvd
  have hle : 2 * y ≤ 1 + x := Nat.le_of_dvd (by omega) h2y
  exact ⟨hle, by omega⟩

private lemma reflTrans_mem_and_decay {S : Finset ℕ} {a c : ℕ}
    (hsub : S ⊆ Finset.Icc 3 (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)))
    (hS : ∀ s ∈ S, s.Prime ∧ ¬ s ∣ 2 ^ a * c)
    {R : ℕ → ℕ → Prop} (hR : ∀ x y, R x y → y ∈ S ∧ y ∣ 1 + x)
    {x y : ℕ} (hx : x ∈ S) (hpath : Relation.ReflTransGen R x y) :
    y ∈ S ∧ y ≤ x ∧ ∃ k : ℕ, 2 ^ k * (y - 1) ≤ x - 1 := by
  induction hpath with
  | refl => exact ⟨hx, le_rfl, 0, by simp⟩
  | @tail u v _ huv ih =>
    obtain ⟨huS, hux, k, hk⟩ := ih
    obtain ⟨hvS, hvdiv⟩ := hR u v huv
    have hstep := edge_halving hsub hS huS hvS hvdiv
    have hv3 : 3 ≤ v := (Finset.mem_Icc.mp (hsub hvS)).1
    refine ⟨hvS, by omega, k + 1, ?_⟩
    calc 2 ^ (k + 1) * (v - 1) = 2 ^ k * (2 * (v - 1)) := by ring
      _ ≤ 2 ^ k * (u - 1) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ x - 1 := hk

theorem r1_h1 :
    ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
      ∀ a : ℕ, ∀ S : Finset ℕ,
        let b := 2 ^ a * c
        let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
        5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
        let edge := fun (x y : ℕ) => y ∈ S ∧ y ∣ 1 + x
        let sole := fun x y => edge x y ∧ ∀ z, edge x z → z = y
        let largest := fun x y => edge x y ∧ ∀ z, edge x z → z ≤ y
        ∀ t ∈ S, ∀ f h : ℕ,
          Relation.ReflTransGen sole t f → largest f h →
          (∃ z, edge f z ∧ z ≠ h) →
          f ∈ S ∧ h ∈ S ∧ ∃ z ∈ S, 3 ≤ z ∧ z < h ∧ 2 * z * h ∣ 1 + f ∧ 6 * h ≤ 1 + f := by
  intro c _ _ a S b u _ _ hsub hS edge sole largest t ht f h htf hfh ⟨z, hfz, hzh⟩
  have hfS : f ∈ S := (reflTrans_mem_and_decay hsub hS (fun _ _ h => h.1) ht htf).1
  have hhS : h ∈ S := hfh.1.1
  have hzS : z ∈ S := hfz.1
  have hf3 : 3 ≤ f := (Finset.mem_Icc.mp (hsub hfS)).1
  have hh3 : 3 ≤ h := (Finset.mem_Icc.mp (hsub hhS)).1
  have hz3 : 3 ≤ z := (Finset.mem_Icc.mp (hsub hzS)).1
  have hzlt : z < h := lt_of_le_of_ne (hfh.2 z hfz) hzh
  have hcop_zh : Nat.Coprime z h := ((hS z hzS).1.coprime_iff_not_dvd).mpr fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq (hS z hzS).1 (hS h hhS).1).mp hd
    omega
  have hzh_dvd : z * h ∣ 1 + f := hcop_zh.mul_dvd_of_dvd_of_dvd hfz.2 hfh.1.2
  have h2zh : 2 * (z * h) ∣ 1 + f :=
    two_mul_dvd_of_odd_prime_pair (hS f hfS).1 hf3 (hS z hzS).1 (hS h hhS).1 hz3 hh3 hzh_dvd
  have h2zh' : 2 * z * h ∣ 1 + f := by simpa [Nat.mul_assoc] using h2zh
  have hle : 2 * z * h ≤ 1 + f := Nat.le_of_dvd (by omega) h2zh'
  have h6 : 6 * h ≤ 1 + f := by
    have : 6 * h ≤ 2 * z * h := Nat.mul_le_mul_right h (by omega)
    omega
  exact ⟨hfS, hhS, z, hzS, hz3, hzlt, h2zh', h6⟩

theorem r3_h1 :
    ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
      ∀ a : ℕ, ∀ S : Finset ℕ,
        let b := 2 ^ a * c
        let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
        5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
        let edge := fun (x y : ℕ) => y ∈ S ∧ y ∣ 1 + x
        let sole := fun x y => edge x y ∧ ∀ z, edge x z → z = y
        let largest := fun x y => edge x y ∧ ∀ z, edge x z → z ≤ y
        ∀ t ∈ S, t ∣ 2 ^ a + 1 → ∀ f h q : ℕ, q ∈ S →
          Relation.ReflTransGen sole t f → largest f h →
          (∃ z, edge f z ∧ z ≠ h) → Relation.ReflTransGen largest h q →
          5 ≤ h ∧ q ≤ h ∧ h < f ∧ f ≤ 2 ^ a + 1 ∧ 6 * q ≤ 2 ^ a + 2 := by
  intro c hc hcore a S b u ha hcard hsub hS edge sole largest t ht htseed f h q hq htf hfh hfork hhq
  obtain ⟨hfS, hhS, z, _, hz3, hzlt, _, h6⟩ :=
    r1_h1 c hc hcore a S ha hcard hsub hS t ht f h htf hfh hfork
  have hft : f ≤ t := (reflTrans_mem_and_decay hsub hS (fun _ _ h => h.1) ht htf).2.1
  have hqh : q ≤ h := (reflTrans_mem_and_decay hsub hS (fun _ _ h => h.1) hhS hhq).2.1
  have ht_le : t ≤ 2 ^ a + 1 := Nat.le_of_dvd (by positivity) htseed
  have hh_prime : h.Prime := (hS h hhS).1
  have hh5 : 5 ≤ h := by
    have : h ≠ 4 := fun h4 => by rw [h4] at hh_prime; exact absurd hh_prime (by decide)
    omega
  exact ⟨hh5, hqh, by omega, le_trans hft ht_le, by omega⟩

end Scratch1052R2H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H2_R3.H1 := Scratch1052R2H2.r3_h1
