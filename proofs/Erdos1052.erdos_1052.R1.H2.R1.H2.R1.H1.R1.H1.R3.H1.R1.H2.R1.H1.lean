import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1_H2_R1
-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R3.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R3.H1.R1.H2.R1
-- Credit: @muhuuh

/-!
The hypotheses are contradictory. With `p = 14379237889` and `v_p(n) % 4 = 2`, `p ^ 2 + 1`
divides `p ^ e + 1`, which divides `2 * n`, and `613 ∣ p ^ 2 + 1`. So `613 ∣ n`.
Every repeated odd prime `z` of `n` has `(z + 1) / (z - 2 - |S|) ≤ 2101 / 2097`, hence `z > 1500`,
so primes up to 1500 dividing `n` are simple and `q + 1 ∣ 2 * n` for them.
Then `614 = 2 * 307` gives `307 ∣ n`, and `308 = 2 * 2 * 7 * 11` gives `11 ∣ n`,
which the small-prime list (only 2, 3, 5, 7, 19, 31 below 152) forbids.
-/

namespace OMA.P_Erdos1052_p11_e2_613

lemma factor_le (S : Finset ℕ) (hS : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hprod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (z : ℕ) (hz : z ∈ S) : ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)) ≤ 2101 / 2097 := by
  set f : ℕ → ℚ := fun y => ((y : ℚ) + 1) / ((y : ℚ) - 2 - (S.card : ℚ)) with hf
  have hpos : ∀ y ∈ S, 1 ≤ f y := by
    intro y hy
    have h := (hS y hy).2
    have h' : ((S.card : ℚ) + 3) ≤ (y : ℚ) := by exact_mod_cast h
    simp only [hf]
    rw [one_le_div (by linarith)]
    have : (0:ℚ) ≤ S.card := by positivity
    linarith
  classical
  change ∏ z ∈ S, f z ≤ 2101 / 2097 at hprod
  change f z ≤ 2101 / 2097
  rw [← Finset.mul_prod_erase S f hz] at hprod
  have h1 : (1 : ℚ) ≤ ∏ x ∈ S.erase z, f x := by
    have := Finset.prod_le_prod (ι := ℕ) (R := ℚ) (s := S.erase z) (f := fun _ => (1:ℚ))
      (g := f) (fun _ _ => zero_le_one) (fun i hi => hpos i (Finset.mem_of_mem_erase hi))
    simpa using this
  have h0 := hpos z hz
  nlinarith

lemma not_mem_small (S : Finset ℕ) (hS : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hprod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (z : ℕ) (hz : z ∈ S) : 1500 < z := by
  have h := factor_le S hS hprod z hz
  have h2 := (hS z hz).2
  have h' : ((S.card : ℚ) + 3) ≤ (z : ℚ) := by exact_mod_cast h2
  rw [div_le_div_iff₀ (by linarith) (by norm_num)] at h
  have : (0:ℚ) ≤ S.card := by positivity
  by_contra hc
  push Not at hc
  have : (z:ℚ) ≤ 1500 := by exact_mod_cast hc
  nlinarith

lemma simple_succ {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (S : Finset ℕ)
    (hSdef : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (hSb : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hprod : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hq : q.Prime) (hq2 : q ≠ 2) (hl : q ≤ 1500) (hd : q ∣ n) : q + 1 ∣ 2 * n := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hns : ¬ q ^ 2 ∣ n := by
    intro h2
    have := not_mem_small S hSb hprod q ((hSdef q).2 ⟨hq, hq2, h2⟩)
    omega
  have hf : n.factorization q = 1 := by
    have h1 := hq.factorization_pos_of_dvd hn0 hd
    by_contra hc
    exact hns ((hq.pow_dvd_iff_le_factorization hn0).2 (by omega))
  have := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1_H2_R1.ufac hn hq hd
  rwa [hf, pow_one] at this

end OMA.P_Erdos1052_p11_e2_613

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1_H2_R1 (ufac layer) in
open OMA.P_Erdos1052_p11_e2_613 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn _hns S hSdef hSb hprod _h4 _h3 _h5 _h7 _h19 _hN _h16 _h64 _h31 hwl _h223 _h32 _h65537
    _he65537 hz _hev _hd he
  exfalso
  have pp : Nat.Prime 14379237889 := ((hSdef _).1 hz).1
  have dz : 14379237889 ∣ n :=
    dvd_trans (dvd_pow_self _ two_ne_zero) ((hSdef _).1 hz).2.2
  have c : n.factorization 14379237889 % (2 * 2) = 2 := by
    rw [show 2 * 2 = 4 from rfl]; exact he
  have hdiv : 613 ∣ 14379237889 ^ 2 + 1 := by norm_num
  have hA : 14379237889 ^ 2 + 1 ∣ 14379237889 ^ n.factorization 14379237889 + 1 :=
    layer (z := 14379237889) (d := 2) c
  have hB : 14379237889 ^ n.factorization 14379237889 + 1 ∣ 2 * n := ufac hn pp dz
  have h613' : 613 ∣ 2 * n := (hdiv.trans hA).trans hB
  have h613 : 613 ∣ n := (by norm_num : Nat.Coprime 613 2).dvd_of_dvd_mul_left h613'
  have h614 : 613 + 1 ∣ 2 * n :=
    simple_succ hn S hSdef hSb hprod (by norm_num) (by norm_num) (by norm_num) h613
  have h307 : 307 ∣ n :=
    Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 2) (by simpa using h614)
  have h308 : 307 + 1 ∣ 2 * n :=
    simple_succ hn S hSdef hSb hprod (by norm_num) (by norm_num) (by norm_num) h307
  have h154 : 154 ∣ n :=
    Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 2) (by simpa using h308)
  have h11 : 11 ∣ n := dvd_trans (by norm_num) h154
  rcases hwl 11 (by norm_num) h11 (by norm_num) with h | h | h | h | h | h <;> norm_num at h
