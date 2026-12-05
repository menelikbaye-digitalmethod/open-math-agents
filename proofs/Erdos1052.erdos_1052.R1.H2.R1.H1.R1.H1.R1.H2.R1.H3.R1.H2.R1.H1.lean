import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1

namespace OMA.E1052.Nineteen292

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 hiding H1 H2 H3 main

private lemma pow_ne_one_of_dvd_pow {P : ℕ} (a : ZMod P) {q z k E R : ℕ} (hq : q.Prime)
    (hz : z.Prime) (hqx : q ∣ z ^ k) (hE : (P - 1) / z = E) (hR : a ^ E = ((R : ℕ) : ZMod P))
    (hne : ((R : ℕ) : ZMod P) ≠ 1) : a ^ ((P - 1) / q) ≠ 1 := by
  have h1 := (Nat.prime_dvd_prime_iff_eq hq hz).mp (hq.dvd_of_dvd_pow hqx)
  subst h1
  rw [hE, hR]
  exact hne

theorem prime_19602880710043505617 : Nat.Prime 19602880710043505617 := by
  refine lucas_primality 19602880710043505617 (11 : ZMod 19602880710043505617) ?_ (fun q hq hd => ?_)
  · rw [show 19602880710043505617 - 1 = 19602880710043505616 from by norm_num]
    reduce_mod_char
  · have e : 19602880710043505617 - 1 = [2 ^ 4, 3 ^ 3, 7 ^ 1, 73 ^ 1, 2347 ^ 1, 26717 ^ 1, 1416167 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact pow_ne_one_of_dvd_pow 11 (z := 2) (k := 4) hq (by norm_num) hqx
        (E := 9801440355021752808) (R := 19602880710043505616) (by norm_num) (by push_cast; reduce_mod_char)
        (zmod_ne_one (by norm_num))
    · exact pow_ne_one_of_dvd_pow 11 (z := 3) (k := 3) hq (by norm_num) hqx
        (E := 6534293570014501872) (R := 4941238039005650678) (by norm_num) (by push_cast; reduce_mod_char)
        (zmod_ne_one (by norm_num))
    · exact pow_ne_one_of_dvd_pow 11 (z := 7) (k := 1) hq (by norm_num) hqx
        (E := 2800411530006215088) (R := 18155219356987506185) (by norm_num) (by push_cast; reduce_mod_char)
        (zmod_ne_one (by norm_num))
    · exact pow_ne_one_of_dvd_pow 11 (z := 73) (k := 1) hq (by norm_num) hqx
        (E := 268532612466349392) (R := 15787037513506703924) (by norm_num) (by push_cast; reduce_mod_char)
        (zmod_ne_one (by norm_num))
    · exact pow_ne_one_of_dvd_pow 11 (z := 2347) (k := 1) hq (by norm_num) hqx
        (E := 8352313894351728) (R := 11069746094553276543) (by norm_num) (by push_cast; reduce_mod_char)
        (zmod_ne_one (by norm_num))
    · exact pow_ne_one_of_dvd_pow 11 (z := 26717) (k := 1) hq (by norm_num) hqx
        (E := 733723124229648) (R := 15371605479806332038) (by norm_num) (by push_cast; reduce_mod_char)
        (zmod_ne_one (by norm_num))
    · exact pow_ne_one_of_dvd_pow 11 (z := 1416167) (k := 1) hq (by norm_num) hqx
        (E := 13842209788848) (R := 3416496384498556845) (by norm_num) (by push_cast; reduce_mod_char)
        (zmod_ne_one (by norm_num))

theorem no_mod_584_eq_292 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ 19) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 19 * ∏ p ∈ P, p)
    (hm : m % 584 = 292) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 19 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨_, S2, _, S4, _, _, _, _⟩ := facts hP hK E
  have hm' : m % (2 * 292) = 292 := hm
  have hd := two_pow_add_one_dvd_of_odd_mul (d := 292) hm'
  rw [show (2 : ℕ) ^ 292 = 2 ^ 200 * 2 ^ 92 by rw [← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ 2 ^ 200 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have gp : 19602880710043505617 ∈ P :=
    S2 19602880710043505617 prime_19602880710043505617 (by norm_num) (hnz (by norm_num))
      (R 19602880710043505617 (by norm_num))
  exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num))
    (R 17 (by norm_num)) 19602880710043505617 gp (by norm_num)

end OMA.E1052.Nineteen292

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
  refine ⟨0, fun n h hiff he _ _ _ hc _ => ?_⟩
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one h h3pf (by norm_num) hs
  rw [he, ha] at E
  exact (OMA.E1052.Nineteen292.no_mod_584_eq_292 hP E hc).elim
