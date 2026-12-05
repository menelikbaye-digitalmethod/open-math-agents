import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R2_H2_R1

/-!
The nonsmooth supplier branch of mattdorman's reduction #43609.
CataP97's supplier bound reduces the search to primes at most 758. The
graph and weight lemmas use MatriX-'s work (#39114 and #42675) and the
ancestor reductions. Eleven candidate successors divide 9600, whose prime factors are 2, 3 and 5.
The remaining twelve nontrivial cases are closed by the finite certificates.
-/

/-!
The path weights, edge estimates and 5-adic budget come from MatriX-'s PR #39114.
The argument below only needs that one supplier of 3 is large. This
proves the uniform supplier bound required by Aryan-Poonacha's PR #39239.
-/
namespace FiveFourSupplier
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

-- Exact beta weights for the 5^4 core; uses ancestor B_step, step_ge, one_add_le_B, two_mul_le.
def beta (q : ℕ) : ℚ :=
  if q = 3 then 1520 / 1137 else
  if q = 7 then 640128 / 514375 else
  if q = 13 then 560112 / 514375 else
  if q = 103 then 520104 / 514375 else
  if q = 823 then 515103 / 514375 else
  if q = 31 then 224 / 213 else
  if q = 61 then 217 / 213 else
  if q = 487 then 4880 / 4869 else
  if q = 127 then 1280 / 1269 else
  if q = 1777 then 4445889 / 4442500 else
  if q = 19 then 800 / 729 else
  if q = 37 then 760 / 729 else
  if q = 73 then 740 / 729 else
  if q = 1021 then 4088 / 4083 else
  if q = 199 then 1400 / 1389 else
  if q = 397 then 1393 / 1389 else
  if q = 79 then 320 / 313 else
  if q = 157 then 316 / 313 else
  if q = 313 then 314 / 313 else
  ((q : ℚ) + 1) / ((q : ℚ) - 1)

private theorem beta_default {p : ℕ}
    (h : ¬ (p = 3 ∨ p = 7 ∨ p = 13 ∨ p = 103 ∨ p = 823 ∨ p = 31 ∨ p = 61 ∨ p = 487 ∨ p = 127 ∨ p = 1777 ∨ p = 19 ∨ p = 37 ∨ p = 73 ∨ p = 1021 ∨ p = 199 ∨ p = 397 ∨ p = 79 ∨ p = 157 ∨ p = 313)) :
    beta p = ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  push_neg at h
  rcases h with ⟨h3, h7, h13, h103, h823, h31, h61, h487, h127, h1777, h19, h37, h73, h1021, h199, h397, h79, h157, h313⟩
  simp only [beta, h3, h7, h13, h103, h823, h31, h61, h487, h127, h1777, h19, h37, h73, h1021, h199, h397, h79, h157, h313, if_false]

private def weightKeys : List ℕ :=
  [3, 7, 13, 103, 823, 31, 61, 487, 127, 1777, 19, 37, 73, 1021, 199, 397, 79, 157, 313]

private theorem bounds_table : ∀ i : Fin weightKeys.length,
    let p := weightKeys.get i
    1 + 1 / (p : ℚ) ≤ beta p ∧ beta p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  decide +kernel

theorem beta_bounds {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ beta p ∧ beta p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  by_cases hm : p ∈ weightKeys
  · obtain ⟨i, hi⟩ := List.mem_iff_get.mp hm
    exact hi ▸ bounds_table i
  · rw [beta_default (by simpa [weightKeys] using hm)]
    exact ⟨one_add_le_B hp, le_rfl⟩

theorem beta_pos {p : ℕ} (hp : 2 ≤ p) : 0 < beta p :=
  lt_of_lt_of_le (by positivity : (0 : ℚ) < 1 + 1 / (p : ℚ)) (beta_bounds hp).1

private abbrev smallEdge (c i : ℕ) : Prop :=
  let p := 2*c*i-1
  (1 + 1/(c:ℚ))*beta p ≤ beta c ∨ p<2 ∨ (3 ∣ p+1 ∧ 3<c) ∨
    ∃ f : Fin 30, 1<f.val ∧ f.val<p ∧ p%f.val=0

private theorem tabulatedEdge {c p k N K : ℕ} (hn : 2 ≤ N)
    (hstop : N ≤ 2*c*(K+1)-1)
    (hfar : (1+1/(c:ℚ))*(((N:ℚ)+1)/((N:ℚ)-1)) ≤ beta c)
    (hsmall : ∀ i : Fin (K+1), smallEdge c i.val) (hk : p+1=2*c*k)
    (hp : p.Prime) (hp5 : p ≠ 5) (hmin : 3 ∣ p+1 → c ≤ 3)
    (hB : beta p ≤ ((p:ℚ)+1)/((p:ℚ)-1)) :
    (1+1/(c:ℚ))*beta p ≤ beta c := by
  by_cases hge : N ≤ p
  · exact step_ge (c := c) hn hge hB hfar
  · have hlt : k < K+1 := by
      by_contra! h
      have hm := Nat.mul_le_mul_left (2*c) h
      omega
    have hs := hsmall ⟨k,hlt⟩
    change (1+1/(c:ℚ))*beta (2*c*k-1) ≤ beta c ∨ (2*c*k-1)<2 ∨
      (3 ∣ (2*c*k-1)+1 ∧ 3<c) ∨
      ∃ f : Fin 30, 1<f.val ∧ f.val<(2*c*k-1) ∧ (2*c*k-1)%f.val=0 at hs
    rw [show 2*c*k-1 = p by omega] at hs
    rcases hs with h | h | ⟨hd, hc⟩ | ⟨f, hf, hfp, hd⟩
    · exact h
    · have := hp.two_le; omega
    · have := hmin hd; omega
    · rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hd) with h | h <;> omega

private theorem smallEdge_7 : ∀ i : Fin 2, smallEdge 7 i.val := by decide +kernel
private theorem smallEdge_13 : ∀ i : Fin 7, smallEdge 13 i.val := by decide +kernel
private theorem smallEdge_103 : ∀ i : Fin 7, smallEdge 103 i.val := by decide +kernel
private theorem smallEdge_823 : ∀ i : Fin 7, smallEdge 823 i.val := by decide +kernel
private theorem smallEdge_31 : ∀ i : Fin 2, smallEdge 31 i.val := by decide +kernel
private theorem smallEdge_61 : ∀ i : Fin 7, smallEdge 61 i.val := by decide +kernel
private theorem smallEdge_487 : ∀ i : Fin 10, smallEdge 487 i.val := by decide +kernel
private theorem smallEdge_127 : ∀ i : Fin 10, smallEdge 127 i.val := by decide +kernel
private theorem smallEdge_1777 : ∀ i : Fin 3, smallEdge 1777 i.val := by decide +kernel
private theorem smallEdge_19 : ∀ i : Fin 2, smallEdge 19 i.val := by decide +kernel
private theorem smallEdge_37 : ∀ i : Fin 2, smallEdge 37 i.val := by decide +kernel
private theorem smallEdge_73 : ∀ i : Fin 10, smallEdge 73 i.val := by decide +kernel
private theorem smallEdge_1021 : ∀ i : Fin 4, smallEdge 1021 i.val := by decide +kernel
private theorem smallEdge_199 : ∀ i : Fin 2, smallEdge 199 i.val := by decide +kernel
private theorem smallEdge_397 : ∀ i : Fin 7, smallEdge 397 i.val := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem beta_edge {p c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hmin3 : 3 ∣ p + 1 → c ≤ 3) (hlarge : 3 ∣ p + 1 → 759 ≤ p)
    (hc : c.Prime) (hc2 : c ≠ 2)
    (hd : c ∣ p + 1) (hc79 : c ≠ 79) (hc157 : c ≠ 157) (hc313 : c ≠ 313) :
    (1 + 1 / (c : ℚ)) * beta p ≤ beta c := by
  have hB := (beta_bounds hp.two_le).2
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hd
  by_cases hs : c = 3 ∨ c = 7 ∨ c = 13 ∨ c = 103 ∨ c = 823 ∨ c = 31 ∨ c = 61 ∨ c = 487 ∨ c = 127 ∨ c = 1777 ∨ c = 19 ∨ c = 37 ∨ c = 73 ∨ c = 1021 ∨ c = 199 ∨ c = 397
  · rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact step_ge (c := 3) (t := 759) (by decide) (hlarge hd) hB (by decide +kernel)
    · exact tabulatedEdge (N := 24) (K := 1) (by decide) (by decide) (by decide +kernel) smallEdge_7 hk hp hp5 hmin3 hB
    · exact tabulatedEdge (N := 181) (K := 6) (by decide) (by decide) (by decide +kernel) smallEdge_13 hk hp hp5 hmin3 hB
    · exact tabulatedEdge (N := 1415) (K := 6) (by decide) (by decide) (by decide +kernel) smallEdge_103 hk hp hp5 hmin3 hB
    · exact tabulatedEdge (N := 10001) (K := 6) (by decide) (by decide) (by decide +kernel) smallEdge_823 hk hp hp5 hmin3 hB
    · exact tabulatedEdge (N := 108) (K := 1) (by decide) (by decide) (by decide +kernel) smallEdge_31 hk hp hp5 hmin3 hB
    · exact tabulatedEdge (N := 853) (K := 6) (by decide) (by decide) (by decide +kernel) smallEdge_61 hk hp hp5 hmin3 hB
    · exact tabulatedEdge (N := 9739) (K := 9) (by decide) (by decide) (by decide +kernel) smallEdge_487 hk hp hp5 hmin3 hB
    · exact tabulatedEdge (N := 2539) (K := 9) (by decide) (by decide) (by decide +kernel) smallEdge_127 hk hp hp5 hmin3 hB
    · exact tabulatedEdge (N := 10001) (K := 2) (by decide) (by decide) (by decide +kernel) smallEdge_1777 hk hp hp5 hmin3 hB
    · exact tabulatedEdge (N := 49) (K := 1) (by decide) (by decide) (by decide +kernel) smallEdge_19 hk hp hp5 hmin3 hB
    · exact tabulatedEdge (N := 134) (K := 1) (by decide) (by decide) (by decide +kernel) smallEdge_37 hk hp hp5 hmin3 hB
    · exact tabulatedEdge (N := 1459) (K := 9) (by decide) (by decide) (by decide +kernel) smallEdge_73 hk hp hp5 hmin3 hB
    · exact tabulatedEdge (N := 8167) (K := 3) (by decide) (by decide) (by decide +kernel) smallEdge_1021 hk hp hp5 hmin3 hB
    · exact tabulatedEdge (N := 696) (K := 1) (by decide) (by decide) (by decide +kernel) smallEdge_199 hk hp hp5 hmin3 hB
    · exact tabulatedEdge (N := 5557) (K := 6) (by decide) (by decide) (by decide +kernel) smallEdge_397 hk hp hp5 hmin3 hB
  · have he : beta c = ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
      apply beta_default
      push_neg at hs ⊢
      rcases hs with ⟨h3, h7, h13, h103, h823, h31, h61, h487, h127, h1777, h19, h37, h73, h1021, h199, h397⟩
      exact ⟨h3, h7, h13, h103, h823, h31, h61, h487, h127, h1777, h19, h37, h73, h1021, h199, h397, hc79, hc157, hc313⟩
    rw [he]
    exact (mul_le_mul_of_nonneg_left hB (by positivity)).trans (B_step hc.two_le (two_mul_le hc hc2 hp hp2 hd))


private theorem beta_ge_one625 {q : ℕ} (hq : q.Prime) : (1 : ℚ) ≤ beta q := by
  have h : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
  linarith [(beta_bounds hq.two_le).1]

private theorem v5_sum_budget625 {m : ℕ} {P T : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hT : T ⊆ P) : ∑ q ∈ T, (q + 1).factorization 5 ≤ 4 := by
  have hb := budget5 hP hP5 E hT
  have hn : (∏ p ∈ T, (p + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p _ => by omega)
  rw [Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 5) hn,
    Nat.factorization_prod (fun p _ => by omega), Finsupp.finsetSum_apply] at hb
  omega

private theorem beta_smooth625 {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hl : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ ({5} : Finset ℕ))
    (hnm : ¬ ∃ k : ℕ, q + 1 = 2 ^ k) (h19 : q ≠ 19) (h79 : q ≠ 79) :
    beta q ≤ (251/250 : ℚ) ^ (q+1).factorization 5 := by
  obtain ⟨k,j,hk,hj,he⟩ := zleaf_form (z := 5) (by norm_num) (by norm_num) hq hq2 hl hnm
  have hd : 5 ∣ q + 1 := by
    rw [he]
    exact (pow_dvd_pow 5 hj).mul_left _
  have hv : 1 ≤ (q+1).factorization 5 :=
    (by decide : Nat.Prime 5).factorization_pos_of_dvd (by omega) hd
  rcases zleaf_cases hq (fun c hc hc2 hcd => Finset.mem_singleton.mp (hl c hc hc2 hcd)) hd
    with h | h | h | h | h
  · exact (h19 h).elim
  · exact (h79 h).elim
  · subst q
    have hv2 : 2 ≤ (199+1 : ℕ).factorization 5 :=
      (Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 5) (by norm_num)).mp (by decide)
    calc beta 199 ≤ (251/250 : ℚ)^2 := by decide +kernel
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hv2
  · subst q
    have hv2 : 2 ≤ (499+1 : ℕ).factorization 5 :=
      (Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 5) (by norm_num)).mp (by decide)
    calc beta 499 ≤ (251/250 : ℚ)^2 := by decide +kernel
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hv2
  · have hB : beta q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := (beta_bounds hq.two_le).2
    calc beta q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := hB
      _ ≤ ((1249 : ℚ) + 1) / ((1249 : ℚ) - 1) := B_anti (by norm_num) h
      _ ≤ (251/250 : ℚ)^1 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hv

private theorem prod_beta_pow625 (T : Finset ℕ)
    (h : ∀ q ∈ T, 0 ≤ beta q ∧ beta q ≤ (251/250 : ℚ)^(q+1).factorization 5) :
    ∏ q ∈ T, beta q ≤ (251/250 : ℚ)^(∑ q ∈ T, (q+1).factorization 5) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert q T hq ih =>
    rw [Finset.prod_insert hq, Finset.sum_insert hq, pow_add]
    exact mul_le_mul (h q (Finset.mem_insert_self _ _)).2
      (ih (fun p hp => h p (Finset.mem_insert_of_mem hp)))
      (Finset.prod_nonneg fun p hp => (h p (Finset.mem_insert_of_mem hp)).1)
      (by positivity)

private theorem nonmersenne_budget625 {m : ℕ} {P L : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hLP : L ⊆ P) (h79 : 79 ∈ P)
    (hl : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ ({5} : Finset ℕ))
    (hnm : ∀ q ∈ L, ¬ ∃ k : ℕ, q + 1 = 2 ^ k) :
    ∏ q ∈ L, beta q ≤ beta 79 * beta 19 * (251/250 : ℚ)^2 := by
  classical
  let U := L.erase 79
  have hUL : U ⊆ L := Finset.erase_subset _ _
  have hU79 : 79 ∉ U := Finset.notMem_erase _ _
  have hTP : insert 79 U ⊆ P := Finset.insert_subset_iff.mpr ⟨h79, hUL.trans hLP⟩
  have hLT : L ⊆ insert 79 U := by
    intro q hq
    by_cases he : q = 79
    · subst q; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨he, hq⟩)
  have hpadded : ∏ q ∈ L, beta q ≤ ∏ q ∈ insert 79 U, beta q :=
    Finset.prod_le_prod_of_subset_of_one_le hLT
      (fun q hq => (beta_pos (hP q (hLP hq)).1.two_le).le)
      (fun q hq _ => beta_ge_one625 (hP q (hTP hq)).1)
  have hb := v5_sum_budget625 hP hP5 E hTP
  have h80 : (79+1 : ℕ).factorization 5 = 1 := by
    have h1 := (Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 5)
      (by norm_num : (79+1 : ℕ) ≠ 0)).mp (by decide : 5^1 ∣ 79+1)
    have h2 : ¬ 2 ≤ (79+1 : ℕ).factorization 5 := by
      intro h
      have hd := (Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 5)
        (by norm_num : (79+1 : ℕ) ≠ 0)).mpr h
      norm_num at hd
    omega
  rw [Finset.sum_insert hU79, h80] at hb
  have hUbudget : ∑ q ∈ U, (q+1).factorization 5 ≤ 3 := by omega
  have hp79 : (0 : ℚ) ≤ beta 79 := (beta_pos (by norm_num : 2 ≤ 79)).le
  have hp19 : (0 : ℚ) ≤ beta 19 := (beta_pos (by norm_num : 2 ≤ 19)).le
  have halpha19 : (251/250 : ℚ) ≤ beta 19 := by decide +kernel
  have hpoint : ∀ q ∈ U, q ≠ 19 →
      0 ≤ beta q ∧ beta q ≤ (251/250 : ℚ)^(q+1).factorization 5 := by
    intro q hq hq19
    have hqL := hUL hq
    have hqP := hP q (hLP hqL)
    exact ⟨(beta_pos hqP.1.two_le).le, beta_smooth625 hqP.1 hqP.2
      (hl q hqL) (hnm q hqL) hq19 (Finset.mem_erase.mp hq).1⟩
  apply hpadded.trans
  rw [Finset.prod_insert hU79, mul_assoc (beta 79) (beta 19)]
  apply mul_le_mul_of_nonneg_left _ hp79
  by_cases h19 : 19 ∈ U
  · let V := U.erase 19
    have hV19 : 19 ∉ V := Finset.notMem_erase _ _
    have hUV : insert 19 V = U := Finset.insert_erase h19
    have h20 : (19+1 : ℕ).factorization 5 = 1 := by
      have h1 := (Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 5)
        (by norm_num : (19+1 : ℕ) ≠ 0)).mp (by decide : 5^1 ∣ 19+1)
      have h2 : ¬ 2 ≤ (19+1 : ℕ).factorization 5 := by
        intro h
        have hd := (Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 5)
          (by norm_num : (19+1 : ℕ) ≠ 0)).mpr h
        norm_num at hd
      omega
    rw [← hUV, Finset.sum_insert hV19, h20] at hUbudget
    have hVbudget : ∑ q ∈ V, (q+1).factorization 5 ≤ 2 := by omega
    rw [← hUV, Finset.prod_insert hV19]
    apply mul_le_mul_of_nonneg_left _ hp19
    exact (prod_beta_pow625 V (fun q hq =>
      hpoint q (Finset.mem_of_mem_erase hq) (Finset.mem_erase.mp hq).1)).trans
      (pow_le_pow_right₀ (by norm_num) hVbudget)
  · calc
      ∏ q ∈ U, beta q ≤ (251/250 : ℚ)^(∑ q ∈ U, (q+1).factorization 5) :=
        prod_beta_pow625 U (fun q hq => hpoint q hq (fun he => h19 (he ▸ hq)))
      _ ≤ (251/250 : ℚ)^3 := pow_le_pow_right₀ (by norm_num) hUbudget
      _ = (251/250 : ℚ) * (251/250)^2 := by ring
      _ ≤ beta 19 * (251/250)^2 := mul_le_mul_of_nonneg_right halpha19 (by positivity)

set_option maxHeartbeats 4000000 in
theorem supplier_le {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ a + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (ha : 20 ≤ a) {r : ℕ} (hrP : r ∈ P) (hr3 : 3 ∣ r + 1) : r ≤ 758 := by
  by_contra! hrlarge
  classical
  obtain ⟨S1, _, S3, _, _, _, S7, S8⟩ := facts hP hK54 E
  have h313 := S7 313 (by norm_num) (by norm_num) (by decide) (by norm_num)
  have h157 := S1 157 (by norm_num) (by norm_num) (by decide) 313 h313 (by norm_num)
  have h79 := S1 79 (by norm_num) (by norm_num) (by decide) 157 h157 (by norm_num)
  have hlarge : ∀ p ∈ P, 3 ∣ p + 1 → 759 ≤ p := by
    intro p hp hp3
    have he := S3 3 (by norm_num) (by norm_num) (by decide) p hp r hrP hp3 hr3
    omega
  have hstep : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({5} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      beta c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * beta p ≤ beta c := by
    intro p hp c hc hd hmin _
    by_cases hc79 : c = 79
    · subst c
      have he := S3 79 (by norm_num) (by norm_num) (by decide) p hp 157 h157 hd (by norm_num)
      subst p
      decide +kernel
    by_cases hc157 : c = 157
    · subst c
      have he := S3 157 (by norm_num) (by norm_num) (by decide) p hp 313 h313 hd (by norm_num)
      subst p
      decide +kernel
    by_cases hc313 : c = 313
    · subst c
      exact (S8 313 (by norm_num) (by norm_num) (by decide) (by norm_num) p hp hd).elim
    exact beta_edge (hP p hp).1 (hP p hp).2 (fun e => h5 (e ▸ hp))
      (hmin 3 Nat.prime_three (by decide) (by decide)) (hlarge p hp)
      (hP c hc).1 (hP c hc).2 hd hc79 hc157 hc313
  obtain ⟨L, hLP, hL, hmain⟩ := master_gen hP hK54 (by norm_num) E beta
    (fun p hp => beta_bounds (hP p hp).1.two_le) hstep
  let M := L.filter (fun q => ∃ k : ℕ, q + 1 = 2 ^ k)
  let Z := L.filter (fun q => ¬ ∃ k : ℕ, q + 1 = 2 ^ k)
  have hm := mersenne_bound beta M (fun q hq => (hP q (hLP (Finset.mem_filter.mp hq).1)).1)
    (fun q hq => (Finset.mem_filter.mp hq).2)
    (fun q hq => ⟨beta_pos (hP q (hLP (Finset.mem_filter.mp hq).1)).1.two_le,
      (beta_bounds (hP q (hLP (Finset.mem_filter.mp hq).1)).1.two_le).2⟩) (by decide +kernel)
  have hZP : Z ⊆ P := (Finset.filter_subset _ _).trans hLP
  have hz := nonmersenne_budget625 hP h5 E hZP h79
    (fun q hq => hL q (Finset.mem_filter.mp hq).1) (fun q hq => (Finset.mem_filter.mp hq).2)
  have hprod : ∏ q ∈ L, beta q ≤
      ((beta 3 * beta 7 * beta 31 * beta 127) * (2048 / 2047)) *
      (beta 79 * beta 19 * (251/250)^2) := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun q => ∃ k : ℕ, q + 1 = 2 ^ k) beta]
    exact mul_le_mul hm hz (Finset.prod_nonneg fun q hq =>
      (beta_pos (hP q (hLP (Finset.mem_filter.mp hq).1)).1.two_le).le) (by decide +kernel)
  have hmain' : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ)^a) * (626/625) * ∏ q ∈ L, beta q := by
    norm_num at hmain ⊢
    exact hmain
  have hpower : (2 : ℚ) ^ 20 ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) ha
  have htime : 1 + 1 / (2 : ℚ) ^ a ≤ 1 + 1 / (2 : ℚ) ^ 20 :=
    add_le_add (le_refl (1 : ℚ)) (one_div_le_one_div_of_le (by positivity) hpower)
  have hcoefficient := mul_le_mul_of_nonneg_right htime (by norm_num : (0 : ℚ) ≤ 626 / 625)
  have htotal := hmain'.trans
    (mul_le_mul hcoefficient hprod
      (Finset.prod_nonneg fun q hq => (beta_pos (hP q (hLP hq)).1.two_le).le)
      (by positivity))
  exact (by decide +kernel : ¬ (2 : ℚ) ≤ (1 + 1 / (2 : ℚ)^20) * (626/625) *
    (((beta 3 * beta 7 * beta 31 * beta 127) * (2048 / 2047)) *
      (beta 79 * beta 19 * (251/250)^2))) htotal

end FiveFourSupplier

namespace FiveEvent
def products (H : Nat) : List Nat → List Nat
  | [] => if 1 ≤ H then [1] else []
  | c :: cs =>
    let rest := products H cs
    rest ++ (rest.map (fun d => c*d)).filter (fun d => decide (d ≤ H))
theorem products_filter_complete (H : Nat) (slots : List Nat) (f : Nat → Bool)
    (hp : ∀ c ∈ slots, 0 < c) (hH : (slots.filter f).prod ≤ H) :
    (slots.filter f).prod ∈ products H slots := by
  induction slots with
  | nil =>
    have h1 : 1 ≤ H := by simpa using hH
    simp [products,h1]
  | cons c cs ih =>
    have hc : 0 < c := hp c (by simp)
    have hcs : ∀ d ∈ cs, 0 < d := fun d hd => hp d (by simp [hd])
    by_cases hf : f c = true
    · have hprod : c * (cs.filter f).prod ≤ H := by
        simpa [hf] using hH
      have htail : (cs.filter f).prod ≤ H := by
        calc
          (cs.filter f).prod = 1 * (cs.filter f).prod := by simp
          _ ≤ c * (cs.filter f).prod := Nat.mul_le_mul_right _ (by omega)
          _ ≤ H := hprod
      have hm := ih hcs htail
      have hfilter : (c::cs).filter f = c :: cs.filter f := by simp [hf]
      rw [hfilter,List.prod_cons,products,List.mem_append]
      right
      exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,hm,rfl⟩,decide_eq_true_eq.mpr hprod⟩
    · have hf' : f c = false := by cases hfc : f c <;> simp_all
      have htail : (cs.filter f).prod ≤ H := by simpa [hf'] using hH
      have hfilter : (c::cs).filter f = cs.filter f := by simp [hf']
      rw [hfilter,products,List.mem_append]
      exact Or.inl (ih hcs htail)
def doubles (H : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel+1, z => if z ≤ H then z :: doubles H fuel (2*z) else []
theorem doubles_complete (H fuel z k : Nat) (hk : k < fuel)
    (hH : z*2^k ≤ H) : z*2^k ∈ doubles H fuel z := by
  induction fuel generalizing z k with
  | zero => omega
  | succ n ih =>
    have hz : z ≤ H := calc
      z = z*1 := by simp
      _ ≤ z*2^k := Nat.mul_le_mul_left _ (by
        have h : 0 < (2:Nat)^k := by positivity
        omega)
      _ ≤ H := hH
    rw [doubles, if_pos hz]
    cases k with
    | zero => simp
    | succ k =>
      have hval : z*2^(k+1) = (2*z)*2^k := by rw [pow_succ]; ac_rfl
      rw [hval] at hH ⊢
      exact List.mem_cons_of_mem _ (ih (2*z) k (by omega) hH)
def shifts (K b hi : Nat) (slots : List Nat) : List Nat :=
  (products (hi+1) slots).flatMap fun d =>
    (List.range (b+1)).flatMap fun j =>
      doubles (hi+1) K (2*(5^j*d))
def candidates (K b lo hi : Nat) (slots : List Nat) : List Nat :=
  ((shifts K b hi slots).map (fun z => z-1)).filter
    (fun p => decide (lo < p ∧ p ≤ hi))
theorem candidate_of_form {K b lo hi p k j : Nat} {slots : List Nat}
    (f : Nat → Bool) (hslots : ∀ c ∈ slots, 0 < c)
    (hk : 1 ≤ k) (hkK : k ≤ K) (hjb : j ≤ b)
    (hlo : lo < p) (hhi : p ≤ hi)
    (hform : p+1 = 2^k*5^j*(slots.filter f).prod) :
    p ∈ candidates K b lo hi slots := by
  let d := (slots.filter f).prod
  have hd : d ≤ hi+1 := by
    have hpow : 1 ≤ 2^k*5^j := by
      have hpos : 0 < (2:Nat)^k*5^j := by positivity
      omega
    calc
      d = 1*d := by simp
      _ ≤ (2^k*5^j)*d := Nat.mul_le_mul_right _ hpow
      _ = p+1 := hform.symm
      _ ≤ hi+1 := by omega
  have hdm : d ∈ products (hi+1) slots := products_filter_complete _ _ f hslots hd
  obtain ⟨r,hr⟩ : ∃ r : Nat, k = r+1 := ⟨k-1,by omega⟩
  have hshift : p+1 = (2*(5^j*d))*2^r := by
    rw [hform,hr,pow_succ]
    change (2^r*2)*5^j*d = _
    ac_rfl
  have hm : p+1 ∈ shifts K b hi slots := by
    unfold shifts
    apply List.mem_flatMap.mpr
    refine ⟨d,hdm,?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨j,List.mem_range.mpr (by omega),?_⟩
    rw [hshift]
    exact doubles_complete _ _ _ _ (by omega) (by rw [← hshift]; omega)
  unfold candidates
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨p+1,hm,by omega⟩,
    decide_eq_true_eq.mpr ⟨hlo,hhi⟩⟩
private theorem list_prod_pos (l : List Nat) (hp : ∀ c ∈ l, c.Prime) :
    0 < l.prod := by
  induction l with
  | nil => simp
  | cons c cs ih =>
    exact Nat.mul_pos (hp c (by simp)).pos (ih (fun d hd => hp d (by simp [hd])))
private theorem list_factorization (l : List Nat) (hn : l.Nodup)
    (hp : ∀ c ∈ l, c.Prime) (q : Nat) :
    l.prod.factorization q = if q ∈ l then 1 else 0 := by
  induction l with
  | nil => simp
  | cons c cs ih =>
    have hc := hp c (by simp)
    have hcs : ∀ d ∈ cs, d.Prime := fun d hd => hp d (by simp [hd])
    obtain ⟨hnot,hnd⟩ := List.nodup_cons.mp hn
    rw [List.prod_cons, Nat.factorization_mul hc.ne_zero (list_prod_pos cs hcs).ne',
      Finsupp.add_apply, ih hnd hcs, hc.factorization, Finsupp.single_apply]
    by_cases he : q=c
    · subst q
      simp [hnot]
    · simp [he,Ne.symm he]
private theorem form_factorization (l : List Nat) (hn : l.Nodup)
    (hp : ∀ c ∈ l, c.Prime) (k j q : Nat) :
    (2^k*5^j*l.prod).factorization q =
      (if q=2 then k else 0)+(if q=5 then j else 0)+(if q∈l then 1 else 0) := by
  have h2 : (2:Nat)^k ≠ 0 := by positivity
  have h3 : (5:Nat)^j ≠ 0 := by positivity
  rw [Nat.factorization_mul (mul_ne_zero h2 h3) (list_prod_pos l hp).ne',
    Nat.factorization_mul h2 h3, Finsupp.add_apply, Finsupp.add_apply,
    Nat.prime_two.factorization_pow,Nat.prime_five.factorization_pow,
    list_factorization l hn hp]
  simp only [Finsupp.single_apply]
  by_cases hq2 : q=2 <;> by_cases hq3 : q=5 <;> simp_all [eq_comm]
theorem divisor_form {n K b : Nat} {slots : List Nat}
    (hn : n ≠ 0) (heven : 2 ∣ n) (hnd : slots.Nodup)
    (hp : ∀ c ∈ slots, c.Prime ∧ 7 ≤ c)
    (hdvd : n ∣ 2^K*5^b*slots.prod) :
    ∃ k j : Nat, 1 ≤ k ∧ k ≤ K ∧ j ≤ b ∧
      n = 2^k*5^j*(slots.filter (fun c => decide (c ∣ n))).prod := by
  classical
  let k := n.factorization 2
  let j := n.factorization 5
  let C := slots.filter (fun c => decide (c ∣ n))
  have hpr : ∀ c ∈ slots, c.Prime := fun c hc => (hp c hc).1
  have hCpr : ∀ c ∈ C, c.Prime := fun c hc => hpr c (List.mem_filter.mp hc).1
  have hCnd : C.Nodup := List.Nodup.filter _ hnd
  have hM : 2^K*5^b*slots.prod ≠ 0 :=
    mul_ne_zero (by positivity) (list_prod_pos slots hpr).ne'
  have hD := (Nat.factorization_prime_le_iff_dvd hn hM).mpr hdvd
  have hbound (q : Nat) (hq : q.Prime) :
      n.factorization q ≤ (if q=2 then K else 0)+(if q=5 then b else 0)+
        (if q∈slots then 1 else 0) := by
    have h := hD q hq
    rwa [form_factorization slots hnd hpr] at h
  have h2 : 2 ∉ slots := fun hc => by have := (hp 2 hc).2; omega
  have h3 : 5 ∉ slots := fun hc => by have := (hp 5 hc).2; omega
  have hC2 : 2 ∉ C := fun hc => h2 (List.mem_filter.mp hc).1
  have hC3 : 5 ∉ C := fun hc => h3 (List.mem_filter.mp hc).1
  have hk : 1 ≤ k := (Nat.prime_two.dvd_iff_one_le_factorization hn).mp heven
  have hkK : k ≤ K := by simpa [k,h2] using hbound 2 Nat.prime_two
  have hjb : j ≤ b := by simpa [j,h3] using hbound 5 Nat.prime_five
  refine ⟨k,j,hk,hkK,hjb,?_⟩
  apply Nat.eq_of_factorization_eq hn
    (mul_ne_zero (by positivity) (list_prod_pos C hCpr).ne')
  intro q
  rw [form_factorization C hCnd hCpr]
  by_cases hq2 : q=2
  · subst q
    simp [k,hC2]
  · by_cases hq3 : q=5
    · subst q
      simp [j,hC3]
    · simp only [if_neg hq2,if_neg hq3,zero_add]
      by_cases hq : q.Prime
      · have hb := hbound q hq
        simp only [if_neg hq2,if_neg hq3,zero_add] at hb
        by_cases hqn : q ∣ n
        · have hl := (hq.dvd_iff_one_le_factorization hn).mp hqn
          have hmem : q ∈ slots := by
            by_contra hnot
            rw [if_neg hnot] at hb
            omega
          have hmC : q ∈ C := List.mem_filter.mpr ⟨hmem,decide_eq_true_eq.mpr hqn⟩
          rw [if_pos hmC]
          rw [if_pos hmem] at hb
          omega
        · have hnot : q ∉ C := fun hm => hqn (decide_eq_true_eq.mp (List.mem_filter.mp hm).2)
          rw [if_neg hnot,Nat.factorization_eq_zero_of_not_dvd hqn]
      · have hnot : q ∉ C := fun hc => hq (hCpr q hc)
        rw [if_neg hnot,Nat.factorization_eq_zero_of_not_prime _ hq]
theorem candidate_of_dvd {K b lo hi p : Nat} {slots : List Nat}
    (hnd : slots.Nodup) (hs : ∀ c ∈ slots, c.Prime ∧ 7 ≤ c)
    (heven : 2 ∣ p+1) (hlo : lo < p) (hhi : p ≤ hi)
    (hdvd : p+1 ∣ 2^K*5^b*slots.prod) :
    p ∈ candidates K b lo hi slots := by
  obtain ⟨k,j,hk,hkK,hj,hf⟩ := divisor_form (by omega : p+1 ≠ 0) heven hnd hs hdvd
  exact candidate_of_form (fun c => decide (c ∣ p+1))
    (fun c hc => (hs c hc).1.pos) hk hkK hj hlo hhi hf
theorem candidate_of_prime_dvd {K b lo hi p : Nat} {slots : List Nat}
    (hnd : slots.Nodup) (hs : ∀ c ∈ slots, c.Prime ∧ 7 ≤ c)
    (hp : p.Prime) (hp5 : 7 ≤ p) (hlo : lo < p) (hhi : p ≤ hi)
    (hdvd : p+1 ∣ 2^K*5^b*slots.prod) :
    p ∈ candidates K b lo hi slots := by
  have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  exact candidate_of_dvd hnd hs (Nat.dvd_of_mod_eq_zero (by omega)) hlo hhi hdvd
def modPow (m a : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % m
  | fuel+1, e =>
    if e=0 then 1 % m else
      let r := modPow m a fuel (e/2)
      (r*r*(a^(e%2))) % m
theorem modPow_lt (m a fuel e : Nat) (hm : 0 < m) :
    modPow m a fuel e < m := by
  cases fuel with
  | zero => exact Nat.mod_lt _ hm
  | succ fuel =>
    simp only [modPow]
    split <;> exact Nat.mod_lt _ hm
theorem modPow_modEq (m a fuel e : Nat) (he : e < 2^fuel) :
    modPow m a fuel e ≡ a^e [MOD m] := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e=0 := by simpa using he
    simp [he0,modPow,Nat.ModEq]
  | succ fuel ih =>
    by_cases he0 : e=0
    · simp [he0,modPow,Nat.ModEq]
    · have hh : e/2 < 2^fuel := by rw [pow_succ] at he; omega
      let r := modPow m a fuel (e/2)
      have hr : r ≡ a^(e/2) [MOD m] := ih (e/2) hh
      simp only [modPow,if_neg he0]
      change (r*r*a^(e%2))%m ≡ a^e [MOD m]
      calc
        (r*r*a^(e%2))%m ≡ r*r*a^(e%2) [MOD m] := by simp [Nat.ModEq]
        _ ≡ a^(e/2)*a^(e/2)*a^(e%2) [MOD m] :=
          (hr.mul hr).mul (Nat.ModEq.refl _)
        _ ≡ a^e [MOD m] := by
          rw [← pow_add,← pow_add]
          have heq : e/2+e/2+e%2=e := by omega
          rw [heq]
theorem modPow_correct (m a fuel e : Nat) (hm : 0 < m) (he : e < 2^fuel) :
    modPow m a fuel e = a^e % m := by
  have h := modPow_modEq m a fuel e he
  change modPow m a fuel e % m = a^e % m at h
  rwa [Nat.mod_eq_of_lt (modPow_lt m a fuel e hm)] at h
def divisorReject (p a : Nat) : Bool := decide (1<a ∧ a<p ∧ p%a=0)
theorem divisorReject_sound {p a : Nat} (h : divisorReject p a = true) : ¬ p.Prime := by
  intro hp
  unfold divisorReject at h
  obtain ⟨ha,hap,hd⟩ := decide_eq_true_eq.mp h
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hd) with h1 | h2 <;> omega
def fermatReject (fuel p a : Nat) : Bool :=
  decide (1<a ∧ a<p ∧ p-1<2^fuel) && !(modPow p a fuel (p-1) == 1)
theorem fermatReject_sound {fuel p a : Nat} (h : fermatReject fuel p a = true) :
    ¬ p.Prime := by
  intro hp
  unfold fermatReject at h
  obtain ⟨hguard,hbad⟩ := (Bool.and_eq_true_eq_eq_true_and_eq_true _ _).mp h
  obtain ⟨ha,hap,hfuel⟩ := decide_eq_true_eq.mp hguard
  have hn : ¬ p ∣ a := fun hd => by
    have hle := Nat.le_of_dvd (by omega : 0<a) hd
    omega
  have hc : a.Coprime p := ((hp.coprime_iff_not_dvd).mpr hn).symm
  have hf := Nat.ModEq.pow_card_sub_one_eq_one hp hc
  change a^(p-1)%p = 1%p at hf
  have hmod : modPow p a fuel (p-1) = 1 := by
    rw [modPow_correct _ _ _ _ hp.pos hfuel,hf,Nat.mod_eq_of_lt hp.one_lt]
  simp [hmod] at hbad
def trialBases : List Nat := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53]
def fermatBases : List Nat := [2,3,5,7,11,13,17,19,23,29,31,37]
def trialReject (p : Nat) : Bool := trialBases.any (divisorReject p)
def autoReject (fuel p : Nat) : Bool :=
  trialReject p || fermatBases.any (fermatReject fuel p)
theorem trialReject_sound {p : Nat} (h : trialReject p = true) : ¬ p.Prime := by
  unfold trialReject at h
  obtain ⟨a,_,ha⟩ := List.any_eq_true.mp h
  exact divisorReject_sound ha
theorem autoReject_sound {fuel p : Nat} (h : autoReject fuel p = true) : ¬ p.Prime := by
  unfold autoReject at h
  rcases (Bool.or_eq_true_eq_eq_true_or_eq_true _ _).mp h with h | h
  · exact trialReject_sound h
  · obtain ⟨a,_,ha⟩ := List.any_eq_true.mp h
    exact fermatReject_sound ha
structure Witness where
  p : Nat
  fermat : Bool
  a : Nat
  deriving DecidableEq, Repr
def witnessOK (fuel p : Nat) (w : Witness) : Bool :=
  (p == w.p) && (if w.fermat then fermatReject fuel p w.a else divisorReject p w.a)
theorem witnessOK_sound {fuel p : Nat} {w : Witness} (h : witnessOK fuel p w = true) :
    ¬ p.Prime := by
  unfold witnessOK at h
  have hr := ((Bool.and_eq_true_eq_eq_true_and_eq_true _ _).mp h).2
  change (if w.fermat then fermatReject fuel p w.a else divisorReject p w.a) = true at hr
  split at hr
  · exact fermatReject_sound hr
  · exact divisorReject_sound hr
def lookupReject (fuel : Nat) (lookup : Nat → Option Witness) (p : Nat) : Bool :=
  match lookup p with
  | none => false
  | some w => witnessOK fuel p w
theorem lookupReject_sound {fuel p : Nat} {lookup : Nat → Option Witness}
    (h : lookupReject fuel lookup p = true) : ¬ p.Prime := by
  unfold lookupReject at h
  cases he : lookup p with
  | none => simp [he] at h
  | some w =>
    rw [he] at h
    exact witnessOK_sound h
def cover (ps : List Nat) (skip reject : Nat → Bool) (edges : List Nat) : Bool :=
  ps.all fun p => edges.contains p || skip p || reject p
theorem cover_sound {ps edges : List Nat} {skip reject : Nat → Bool} {p : Nat}
    (hcheck : cover ps skip reject edges = true) (hp : p ∈ ps)
    (hskip : skip p = false) (hreject : reject p = false) : p ∈ edges := by
  unfold cover at hcheck
  have h := (List.all_eq_true.mp hcheck) p hp
  simpa [hskip,hreject] using h
theorem cover_prime {ps edges : List Nat} {skip reject : Nat → Bool} {p : Nat}
    (hcheck : cover ps skip reject edges = true) (hp : p ∈ ps) (hpr : p.Prime)
    (hskip : skip p = false) (hr : ∀ q, reject q = true → ¬ q.Prime) :
    p ∈ edges := by
  cases hb : reject p with
  | false => exact cover_sound hcheck hp hskip hb
  | true => exact False.elim (hr p hb hpr)
end FiveEvent
namespace FiveLarge
structure Frac where
  n : Nat
  d : Nat
  deriving DecidableEq, Repr
def Frac.mul (a b : Frac) : Frac := ⟨a.n*b.n, a.d*b.d⟩
def Frac.pow (a : Frac) (k : Nat) : Frac := ⟨a.n^k,a.d^k⟩
def Frac.val (a : Frac) : ℚ := (a.n : ℚ)/a.d
def aWeight (p : Nat) : Frac := ⟨p+1,p⟩
def bWeight (p : Nat) : Frac := ⟨p+1,p-1⟩
structure Cfg where
  lower : Frac
  upper : Frac
  K : Nat
  fixed : List Nat
  lowerDen : 0 < lower.d
  upperDen : 0 < upper.d
def ltL (cfg : Cfg) (a : Frac) : Bool :=
  decide (a.n*cfg.lower.d < cfg.lower.n*a.d)
def ltU (cfg : Cfg) (a : Frac) : Bool :=
  decide (a.n*cfg.upper.d < cfg.upper.n*a.d)
structure St where
  last : Nat
  slots : List Nat
  b : Nat
  w : Frac
  deriving DecidableEq, Repr
structure Edge where
  p : Nat
  k : Nat
  j : Nat
  consumed : List Nat
  deriving DecidableEq, Repr
def init (cfg : Cfg) : St :=
  ⟨3,[],3,cfg.fixed.foldl (fun acc p => acc.mul (aWeight p)) ⟨1,1⟩⟩
def mExponents : List Nat := [2, 3, 5, 7, 13, 17, 19, 31, 61]
def mValues : List Nat := [3, 7, 31, 127, 8191, 131071, 524287, 2147483647, 2305843009213693951]
def mDivisors : List Nat := [0, 0, 0, 0, 3, 0, 3, 0, 3, 7, 3, 23, 3, 0, 3, 7, 3, 0, 3, 0, 3, 7, 3, 47, 3, 31, 3, 7, 3, 233, 3, 0, 3, 7, 3, 31, 3, 223, 3, 7, 3, 13367, 3, 431, 3, 7, 3, 2351, 3, 127, 3, 7, 3, 6361, 3, 31, 3, 7, 3, 179951, 3, 0]
def mDiv (k : Nat) : Nat := mDivisors[k]?.getD 0
def mCheck (k : Nat) : Bool :=
  decide (k < 2) || mExponents.contains k ||
    FiveEvent.divisorReject (2^k-1) (mDiv k)
private theorem mCheck_all : (List.range 62).all mCheck = true := by decide
private theorem mExp_allowed {q k : Nat} (hq : q.Prime)
    (hk : q+1=2^k) (h62 : k<62) : k ∈ mExponents := by
  have hm := (List.all_eq_true.mp mCheck_all) k (List.mem_range.mpr h62)
  have heq : 2^k-1=q := by omega
  simp only [mCheck, Bool.or_eq_true, decide_eq_true_eq, or_assoc] at hm
  rcases hm with hlt | hmem | h
  · have hp := hq.two_le
    interval_cases k <;> norm_num at hk <;> omega
  · simpa using hmem
  · rw [heq] at h
    exact False.elim (FiveEvent.divisorReject_sound h hq)
private theorem mValues_map :
    mExponents.map (fun k => 2^k-1) = mValues := by decide
private theorem mValues_nodup : mValues.Nodup := by decide
private theorem mValues_ge (p : Nat) (hp : p ∈ mValues) : 2 ≤ p := by
  simp only [mValues,List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with h|h|h|h|h|h|h|h|h <;> omega
private theorem mSmall {q k : Nat} (hq : q.Prime) (hk : q+1=2^k)
    (hsmall : q<2^62-1) : q ∈ mValues := by
  have hk62 : k<62 := by
    by_contra! hn
    have hp : 2^62 ≤ 2^k := Nat.pow_le_pow_right (by norm_num) hn
    omega
  rw [← mValues_map]
  exact List.mem_map.mpr ⟨k,mExp_allowed hq hk hk62,by omega⟩
def mt (x : Nat) : Frac :=
  mValues.foldl (fun acc p => acc.mul (if x<p then bWeight p else ⟨1,1⟩))
    ⟨2^60,2^60-1⟩
def cap (s : St) (x : Nat) : Frac :=
  s.slots.foldl (fun acc c => acc.mul (bWeight (max (x+1) (2*c-1))))
    ((s.w.mul (mt x)).mul ((bWeight (x+1)).pow s.b))
def next (s : St) (e : Edge) : St :=
  let slots := s.slots.filter (fun c => !(e.consumed.contains c))
  ⟨e.p, slots ++ [e.p], s.b-e.j, s.w.mul (aWeight e.p)⟩
def cand (cfg : Cfg) (s : St) (lo hi : Nat) : List Nat :=
  FiveEvent.candidates cfg.K s.b lo hi s.slots
def skip (cfg : Cfg) (s : St) (p : Nat) : Bool :=
  cfg.fixed.contains p || !(ltU cfg (s.w.mul (aWeight p)))
def shape (s : St) (e : Edge) : Bool :=
  decide (1 ≤ e.k ∧ e.j ≤ s.b ∧ e.consumed.Nodup) &&
  e.consumed.all s.slots.contains &&
  decide (e.p+1 = 2^e.k * 5^e.j * e.consumed.prod)
def checkPrune (cfg : Cfg) (s : St) : Bool :=
  decide (3 ≤ s.last ∧ 0 < s.w.d ∧ 0 < s.w.n) &&
  ltL cfg s.w && ltL cfg (cap s s.last)
def checkBranch (cfg : Cfg) (s : St) (lo hi : Nat) (es : List Edge) : Bool :=
  decide (3 ≤ s.last ∧ 0 < s.w.d ∧ 0 < s.w.n ∧
    s.last ≤ lo ∧ s.last ≤ hi ∧ hi+1 ≤ 2^cfg.K) &&
  ltL cfg s.w && ((lo == s.last) || !(ltU cfg (s.w.mul (aWeight lo)))) &&
  ltL cfg (cap s hi) &&
  FiveEvent.cover (cand cfg s lo hi) (skip cfg s)
    (FiveEvent.autoReject cfg.K) (es.map Edge.p) && es.all (shape s)
structure Rules (cfg : Cfg) (V : St → Prop) : Prop where
  prune : ∀ s, checkPrune cfg s = true → ¬ V s
  branch : ∀ s lo hi es, checkBranch cfg s lo hi es = true →
    (∀ e ∈ es, ¬ V (next s e)) → ¬ V s
structure Valid (cfg : Cfg) (s : St) (T : Finset Nat) : Prop where
  last_ge : 3 ≤ s.last
  slots_nodup : s.slots.Nodup
  slots_prime : ∀ q ∈ s.slots, q.Prime ∧ 7 ≤ q ∧ (q ≤ s.last ∨ q ∈ cfg.fixed)
  future_prime : ∀ p ∈ T, p.Prime ∧ 7 ≤ p ∧ s.last < p
  children : ∀ p ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 5 → c ∣ p+1 →
    c ∈ s.slots.toFinset ∪ T
  unique_supply : ∀ p ∈ T, ∀ p' ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 5 →
    c ∣ p+1 → c ∣ p'+1 → p = p'
  square_free_supply : ∀ p ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 5 →
    ¬ c*c ∣ p+1
  excluded : ∀ p ∈ T, p ∉ cfg.fixed
  budget : ¬ 5^(s.b+1) ∣ ∏ p ∈ T, (p+1)
  weight_pos : 0 < s.w.n ∧ 0 < s.w.d
  weight_lo : cfg.lower.val ≤ s.w.val * ∏ p ∈ T, (1+1/(p:ℚ))
  weight_hi : s.w.val * ∏ p ∈ T, (1+1/(p:ℚ)) < cfg.upper.val
def Viable (cfg : Cfg) (s : St) : Prop := ∃ T : Finset Nat, Valid cfg s T
variable {cfg : Cfg}
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
private def AW (p : Nat) : ℚ := 1 + 1 / (p : ℚ)
private def BW (p : Nat) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
private theorem aw_ge (p : Nat) : 1 ≤ AW p := by
  unfold AW
  exact le_add_of_nonneg_right (by positivity)
private theorem aw_pos (p : Nat) : 0 < AW p := by
  have := aw_ge p
  linarith
private theorem bw_ge {p : Nat} (hp : 2 ≤ p) : 1 ≤ BW p :=
  (aw_ge p).trans (one_add_le_B hp)
private theorem bw_pos {p : Nat} (hp : 2 ≤ p) : 0 < BW p := by
  have := bw_ge hp
  linarith
private theorem aw_anti {p q : Nat} (hp : 0 < p) (hpq : p ≤ q) :
    AW q ≤ AW p := by
  unfold AW
  have hp' : (0 : ℚ) < p := by exact_mod_cast hp
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  have hq' : (0 : ℚ) < q := by linarith
  exact add_le_add_right (one_div_le_one_div_of_le hp' hpq') _
private theorem val_mul (a b : Frac) : (a.mul b).val = a.val * b.val := by
  simp only [Frac.mul, Frac.val, Nat.cast_mul, div_mul_div_comm]
private theorem val_pow (a : Frac) (k : Nat) : (a.pow k).val = a.val ^ k := by
  simp [Frac.pow, Frac.val, div_pow]
private theorem val_a {p : Nat} (hp : 0 < p) : (aWeight p).val = AW p := by
  have h : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  simp only [aWeight, Frac.val, AW, Nat.cast_add, Nat.cast_one]
  field_simp
private theorem val_b {p : Nat} (hp : 2 ≤ p) : (bWeight p).val = BW p := by
  simp [bWeight, Frac.val, BW, Nat.cast_sub (by omega : 1 ≤ p)]
private theorem val_pos {a : Frac} (hn : 0 < a.n) (hd : 0 < a.d) :
    0 < a.val := by
  exact div_pos (by exact_mod_cast hn) (by exact_mod_cast hd)
private theorem ltL_iff {a : Frac} (hd : 0 < a.d) :
    ltL cfg a = true ↔ a.val < cfg.lower.val := by
  have hd' : (0:ℚ) < a.d := by exact_mod_cast hd
  have hL : (0:ℚ) < cfg.lower.d := by exact_mod_cast cfg.lowerDen
  rw [ltL,decide_eq_true_eq]
  change (a.n*cfg.lower.d < cfg.lower.n*a.d) ↔
    (a.n:ℚ)/a.d < (cfg.lower.n:ℚ)/cfg.lower.d
  rw [div_lt_div_iff₀ hd' hL]
  constructor <;> intro h <;> exact_mod_cast h
private theorem ltU_iff {a : Frac} (hd : 0 < a.d) :
    ltU cfg a = true ↔ a.val < cfg.upper.val := by
  have hd' : (0:ℚ) < a.d := by exact_mod_cast hd
  have hU : (0:ℚ) < cfg.upper.d := by exact_mod_cast cfg.upperDen
  rw [ltU,decide_eq_true_eq]
  change (a.n*cfg.upper.d < cfg.upper.n*a.d) ↔
    (a.n:ℚ)/a.d < (cfg.upper.n:ℚ)/cfg.upper.d
  rw [div_lt_div_iff₀ hd' hU]
  constructor <;> intro h <;> exact_mod_cast h
private theorem fold_val (l : List Nat) (f : Nat → Frac) (a : Frac) :
    (l.foldl (fun acc p => acc.mul (f p)) a).val =
      a.val * (l.map (fun p => (f p).val)).prod := by
  induction l generalizing a with
  | nil => simp
  | cons p l ih =>
    simp only [List.foldl_cons, ih, val_mul, List.map_cons, List.prod_cons, mul_assoc]
private theorem fold_den (l : List Nat) (f : Nat → Frac) (a : Frac)
    (ha : 0 < a.d) (hf : ∀ p ∈ l, 0 < (f p).d) :
    0 < (l.foldl (fun acc p => acc.mul (f p)) a).d := by
  induction l generalizing a with
  | nil => exact ha
  | cons p l ih =>
    simp only [List.foldl_cons]
    apply ih
    · exact Nat.mul_pos ha (hf p (by simp))
    · intro q hq
      exact hf q (by simp [hq])
private theorem mt_den (x : Nat) : 0 < (mt x).d := by
  unfold mt
  apply fold_den
  · decide
  · intro p hp
    have hp2 := mValues_ge p hp
    split
    · change 0 < p-1
      omega
    · decide
private theorem cap_den {s : St} {x : Nat} (hx : 3 ≤ x) (hd : 0 < s.w.d) :
    0 < (cap s x).d := by
  unfold cap
  apply fold_den
  · change 0 < (s.w.d * (mt x).d) * (x+1-1)^s.b
    exact Nat.mul_pos (Nat.mul_pos hd (mt_den x)) (pow_pos (by omega) _)
  · intro p hp
    change 0 < max (x+1) (2*p-1)-1
    have := le_max_left (x+1) (2*p-1)
    omega
private def MB (x p : Nat) : ℚ := if x < p then BW p else 1
private theorem mb_ge (x : Nat) {p : Nat} (hp : 2 ≤ p) : 1 ≤ MB x p := by
  unfold MB
  split <;> first | exact bw_ge hp | exact le_rfl
private theorem mt_val (x : Nat) :
    (mt x).val = (∏ p ∈ mValues.toFinset, MB x p) *
      ((2^60 : ℚ)/(2^60-1)) := by
  unfold mt
  rw [fold_val,List.prod_toFinset _ mValues_nodup]
  have hm : mValues.map (fun p => (if x<p then bWeight p else ⟨1,1⟩ : Frac).val) =
      mValues.map (MB x) := by
    apply List.map_congr_left
    intro p hp
    by_cases hxp : x<p
    · simp only [MB,if_pos hxp]
      exact val_b (mValues_ge p hp)
    · simp [MB,hxp,Frac.val]
  rw [hm]
  change ((2^60 : Nat) : ℚ) / (((2^60 : Nat)-1 : Nat) : ℚ) *
    (mValues.map (MB x)).prod = _
  norm_num <;> ring
theorem mersenne_large (x : Nat) (R : Finset Nat)
    (hp : ∀ p ∈ R, p.Prime)
    (hm : ∀ p ∈ R, ∃ k : Nat, p+1=2^k)
    (hx : ∀ p ∈ R, x<p) :
    ∏ p ∈ R, BW p ≤ (mt x).val := by
  classical
  let S := R.filter (fun p => p<2^62-1)
  let Q := R.filter (fun p => ¬p<2^62-1)
  have hS : S ⊆ R := Finset.filter_subset _ _
  have hQ : Q ⊆ R := Finset.filter_subset _ _
  have hsub : S ⊆ mValues.toFinset := by
    intro p hps
    obtain ⟨k,hk⟩ := hm p (hS hps)
    exact List.mem_toFinset.mpr (mSmall (hp p (hS hps)) hk (Finset.mem_filter.mp hps).2)
  have hB : (∏ p ∈ S, BW p) = ∏ p ∈ S, MB x p :=
    Finset.prod_congr rfl (fun p hps => (if_pos (hx p (hS hps))).symm)
  have hsmall : (∏ p ∈ S, BW p) ≤ ∏ p ∈ mValues.toFinset, MB x p := by
    rw [hB]
    apply Finset.prod_le_prod_of_subset_of_one_le hsub
    · intro p hps
      exact le_trans (by norm_num) (mb_ge x (hp p (hS hps)).two_le)
    · intro p hpm _
      exact mb_ge x (mValues_ge p (List.mem_toFinset.mp hpm))
  have htail : (∏ p ∈ Q, BW p) ≤ (2^60 : ℚ)/(2^60-1) := by
    have ht := tail_bound Q.card Q (2^62-1) rfl (by norm_num)
      (fun p hpq => by have hh := (Finset.mem_filter.mp hpq).2; omega)
      (fun p hpq p' hpq' hlt => by
        obtain ⟨k,hk⟩ := hm p (hQ hpq)
        obtain ⟨k',hk'⟩ := hm p' (hQ hpq')
        have hkk : k<k' := by
          by_contra! hn
          have hh : 2^k' ≤ 2^k := Nat.pow_le_pow_right (by norm_num) hn
          omega
        have hh : 2^(k+1) ≤ 2^k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at hh
        omega)
    convert ht using 1 <;> norm_num [BW]
  have hsplit : (∏ p ∈ R, BW p) = (∏ p ∈ S, BW p) * ∏ p ∈ Q, BW p :=
    (Finset.prod_filter_mul_prod_filter_not R (fun p => p<2^62-1) BW).symm
  rw [hsplit,mt_val]
  exact mul_le_mul hsmall htail
    (Finset.prod_nonneg (fun p hpq => (bw_pos (hp p (hQ hpq)).two_le).le))
    (Finset.prod_nonneg (fun p hpm => (le_trans (by norm_num) (mb_ge x (mValues_ge p (List.mem_toFinset.mp hpm))))))
private theorem cap_val {s : St} {x : Nat} (hx : 3 ≤ x) (hn : s.slots.Nodup) :
    (cap s x).val = s.w.val * (mt x).val * BW (x+1)^s.b *
      ∏ c ∈ s.slots.toFinset, BW (max (x+1) (2*c-1)) := by
  unfold cap
  rw [fold_val, val_mul, val_mul, val_pow, val_b (by omega)]
  rw [List.prod_toFinset _ hn]
  have hmap : s.slots.map (fun p => (bWeight (max (x+1) (2*p-1))).val) =
      s.slots.map (fun p => BW (max (x+1) (2*p-1))) := by
    apply List.map_congr_left
    intro p hp
    exact val_b (by have := le_max_left (x+1) (2*p-1); omega)
  rw [hmap]
private theorem weight_prod_ge (T : Finset Nat) : 1 ≤ ∏ p ∈ T, AW p := by
  exact Finset.one_le_prod (fun p hp => aw_ge p)
private theorem budget_sum {s : St} {T : Finset Nat} (h : Valid cfg s T) :
    ∑ p ∈ T, (p+1).factorization 5 ≤ s.b := by
  have h0 : (∏ p ∈ T, (p+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p _ => by omega)
  have hb := h.budget
  rw [Nat.prime_five.pow_dvd_iff_le_factorization h0,
    Nat.factorization_prod_apply (fun p _ => by omega)] at hb
  omega
private theorem budget_card {s : St} {T R : Finset Nat} (h : Valid cfg s T)
    (hR : R ⊆ T) (h3 : ∀ p ∈ R, 5 ∣ p+1) : R.card ≤ s.b := by
  calc
    R.card = ∑ p ∈ R, (1 : Nat) := by simp
    _ ≤ ∑ p ∈ R, (p+1).factorization 5 :=
      Finset.sum_le_sum (fun p hp => Nat.prime_five.factorization_pos_of_dvd (by omega) (h3 p hp))
    _ ≤ ∑ p ∈ T, (p+1).factorization 5 :=
      Finset.sum_le_sum_of_subset_of_nonneg hR (fun _ _ _ => Nat.zero_le _)
    _ ≤ s.b := budget_sum h
private theorem child_lt {p c : Nat} (hp : p.Prime) (hp2 : p ≠ 2)
    (hc : c.Prime) (hc2 : c ≠ 2) (hd : c ∣ p+1) : c < p := by
  have hh := two_mul_le hc hc2 hp hp2 hd
  have hc' := hc.two_le
  omega
theorem sharp_sound {s : St} {T : Finset Nat} (h : Valid cfg s T)
    {x : Nat} (hx : s.last ≤ x) (hTx : ∀ p ∈ T, x < p) :
    s.w.val * (∏ p ∈ T, AW p) ≤ (cap s x).val := by
  classical
  have hx3 : 3 ≤ x := h.last_ge.trans hx
  let O := s.slots.toFinset
  have hO : ∀ p ∈ O, p.Prime ∧ 7 ≤ p := by
    intro p hp
    have h' := h.slots_prime p (List.mem_toFinset.mp hp)
    exact ⟨h'.1,h'.2.1⟩
  have hdis : Disjoint O T := Finset.disjoint_left.mpr (fun p hp hpt => by
    rcases (h.slots_prime p (List.mem_toFinset.mp hp)).2.2 with hm | hm
    · exact (not_lt_of_ge (hm.trans hx)) (hTx p hpt)
    · exact h.excluded p hpt hm)
  have hnot : ∀ p ∈ T, p ∉ O := fun p hp ho => Finset.disjoint_left.mp hdis ho hp
  obtain ⟨g,hg⟩ := exists_child ({5} : Finset Nat)
  let f : Nat → Nat := fun p => if p ∈ O then 1 else g p
  let β : Nat → ℚ := fun p => if p ∈ O then AW p * BW (max (x+1) (2*p-1)) else BW p
  have hmem : ∀ p ∈ O ∪ T, 7 ≤ p := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact (hO p hp).2
    · exact (h.future_prime p hp).2.1
  have hone : 1 ∉ O ∪ T := fun hh => by have := hmem 1 hh; omega
  have hf : ∀ p ∈ T, f p = g p := fun p hp => if_neg (hnot p hp)
  have hchild : ∀ p ∈ T, g p ≠ 1 → g p ∈ O ∪ T := by
    intro p hp hne
    obtain ⟨hpr,h2,h3⟩ := (hg p).2.2.1 hne
    exact h.children p hp _ hpr h2 (by simpa using h3) (hg p).1
  have hβ : ∀ p ∈ O ∪ T, AW p ≤ β p := by
    intro p hp
    by_cases ho : p ∈ O
    · change AW p ≤ if p ∈ O then AW p * BW (max (x+1) (2*p-1)) else BW p
      rw [if_pos ho]
      have hb := bw_ge (p := max (x+1) (2*p-1)) (by have := le_max_left (x+1) (2*p-1); omega)
      nlinarith [mul_nonneg (aw_pos p).le (sub_nonneg.mpr hb)]
    · simpa [β,ho,AW,BW] using (one_add_le_B (p := p) (by have := hmem p hp; omega))
  have hpath := path_bound f β (O ∪ T).card (O ∪ T) rfl
    (fun p hp => by have := hmem p hp; omega)
    (fun p hp hfp => by
      have ho : p ∉ O := by
        intro ho
        exact hone (by simpa [f,ho] using hfp)
      have ht := (Finset.mem_union.mp hp).resolve_left ho
      have hne : g p ≠ 1 := fun he => hone (by simpa [f,ho,he] using hfp)
      obtain ⟨hc,hc2,_⟩ := (hg p).2.2.1 hne
      rw [hf p ht]
      exact child_lt (h.future_prime p ht).1 (by have := hmem p hp; omega) hc hc2 (hg p).1)
    (fun p hp p' hp' hfp he => by
      have ho : p ∉ O := by
        intro ho
        exact hone (by simpa [f,ho] using hfp)
      have ho' : p' ∉ O := by
        intro ho'
        have hfp' : f p' ∈ O ∪ T := he ▸ hfp
        exact hone (by simpa [f,ho'] using hfp')
      have ht := (Finset.mem_union.mp hp).resolve_left ho
      have ht' := (Finset.mem_union.mp hp').resolve_left ho'
      have hne : g p ≠ 1 := fun hh => hone (by simpa [f,ho,hh] using hfp)
      obtain ⟨hc,hc2,hc3⟩ := (hg p).2.2.1 hne
      have he' : g p = g p' := by simpa [f,ho,ho'] using he
      exact h.unique_supply p ht p' ht' _ hc hc2 (by simpa using hc3) (hg p).1 (by rw [he']; exact (hg p').1))
    (fun p hp => hβ p hp)
    (fun p hp hfp => by
      have ho : p ∉ O := by
        intro ho
        exact hone (by simpa [f,ho] using hfp)
      have ht := (Finset.mem_union.mp hp).resolve_left ho
      have hne : g p ≠ 1 := fun hh => hone (by simpa [f,ho,hh] using hfp)
      obtain ⟨hc,hc2,_⟩ := (hg p).2.2.1 hne
      have hd := two_mul_le hc hc2 (h.future_prime p ht).1 (by have := hmem p hp; omega) (hg p).1
      rw [hf p ht]
      change AW (g p) * β p ≤ β (g p)
      rw [show β p = BW p from if_neg ho]
      by_cases hco : g p ∈ O
      · rw [show β (g p) = AW (g p) * BW (max (x+1) (2*g p-1)) from if_pos hco]
        have hmax : max (x+1) (2*g p-1) ≤ p := max_le (by have := hTx p ht; omega) (by omega)
        exact mul_le_mul_of_nonneg_left (B_anti (by have := le_max_left (x+1) (2*g p-1); omega) hmax) (aw_pos _).le
      · rw [show β (g p) = BW (g p) from if_neg hco]
        exact B_step hc.two_le hd)
  let R := T.filter (fun p => g p = 1)
  have hroot : (O ∪ T).filter (fun p => f p ∉ O ∪ T) = O ∪ R := by
    ext p
    constructor
    · intro hp
      obtain ⟨hp,hn⟩ := Finset.mem_filter.mp hp
      apply Finset.mem_union.mpr
      rcases Finset.mem_union.mp hp with ho | ht
      · exact Or.inl ho
      · right
        apply Finset.mem_filter.mpr
        refine ⟨ht,?_⟩
        by_contra he
        exact hn (by rw [hf p ht]; exact hchild p ht he)
    · intro hp
      apply Finset.mem_filter.mpr
      rcases Finset.mem_union.mp hp with ho | hr
      · exact ⟨Finset.mem_union.mpr (Or.inl ho),by simpa [f,ho] using hone⟩
      · obtain ⟨ht,hg1⟩ := Finset.mem_filter.mp hr
        exact ⟨Finset.mem_union.mpr (Or.inr ht),by rw [hf p ht,hg1]; exact hone⟩
  have hR : R ⊆ T := Finset.filter_subset _ _
  have hdisR : Disjoint O R := Finset.disjoint_left.mpr (fun p hp hr =>
    Finset.disjoint_left.mp hdis hp (hR hr))
  have hBO : (∏ p ∈ O, β p) =
      (∏ p ∈ O, AW p) * ∏ p ∈ O, BW (max (x+1) (2*p-1)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun p hp => if_pos hp)
  have hBR : (∏ p ∈ R, β p) = ∏ p ∈ R, BW p := by
    exact Finset.prod_congr rfl (fun p hp => if_neg (hnot p (hR hp)))
  change (∏ p ∈ O ∪ T, AW p) ≤ ∏ p ∈ (O ∪ T).filter (fun p => f p ∉ O ∪ T), β p at hpath
  rw [hroot, Finset.prod_union hdis, Finset.prod_union hdisR, hBO,hBR] at hpath
  have hOpos : 0 < ∏ p ∈ O, AW p := Finset.prod_pos (fun p _ => aw_pos p)
  have hTbound : (∏ p ∈ T, AW p) ≤
      (∏ p ∈ O, BW (max (x+1) (2*p-1))) * ∏ p ∈ R, BW p := by
    apply le_of_mul_le_mul_left _ hOpos
    rwa [← mul_assoc]
  let R3 := R.filter (fun p => 5 ∣ p+1)
  let RM := R.filter (fun p => ¬ 5 ∣ p+1)
  have hR3 : R3 ⊆ T := (Finset.filter_subset _ _).trans hR
  have hRM : RM ⊆ T := (Finset.filter_subset _ _).trans hR
  have hb3 : (∏ p ∈ R3, BW p) ≤ BW (x+1)^s.b := by
    apply prod_le_pow_of_card (bw_ge (by omega))
    · intro p hp
      have hpx := hTx p (hR3 hp)
      exact ⟨(bw_pos (by omega)).le, B_anti (by omega) (by omega)⟩
    · exact budget_card h hR3 (fun p hp => (Finset.mem_filter.mp hp).2)
  have hbM : (∏ p ∈ RM, BW p) ≤ (mt x).val := by
    have hmer : ∀ p ∈ RM, ∃ k, p+1 = 2^k := by
      intro p hp
      have hr := (Finset.mem_filter.mp hp).1
      have hg1 := (Finset.mem_filter.mp hr).2
      have h3 := (Finset.mem_filter.mp hp).2
      have hno : ∀ c : Nat, c.Prime → c ≠ 2 → ¬ c ∣ p+1 := by
        intro c hc hc2 hd
        have h' := (hg p).2.1 hg1 c hc hc2 hd
        have : c = 5 := by simpa using h'
        exact h3 (this ▸ hd)
      exact two_pow_of_no_odd_prime hno
    exact mersenne_large x RM (fun p hp => (h.future_prime p (hRM hp)).1)
      hmer (fun p hp => hTx p (hRM hp))
  have hsplit : (∏ p ∈ R, BW p) =
      (∏ p ∈ R3, BW p) * ∏ p ∈ RM, BW p :=
    (Finset.prod_filter_mul_prod_filter_not R (fun p => 5 ∣ p+1) BW).symm
  have hRMnonneg : 0 ≤ ∏ p ∈ RM, BW p :=
    Finset.prod_nonneg (fun p hp => (bw_pos (by have := hTx p (hRM hp); omega)).le)
  have hRcap : (∏ p ∈ R, BW p) ≤ BW (x+1)^s.b * (mt x).val := by
    rw [hsplit]
    exact mul_le_mul hb3 hbM hRMnonneg (pow_nonneg (bw_pos (by omega)).le _)
  have hslotnonneg : 0 ≤ ∏ p ∈ O, BW (max (x+1) (2*p-1)) :=
    Finset.prod_nonneg (fun p _ => (bw_pos (by have := le_max_left (x+1) (2*p-1); omega)).le)
  have hfinal := mul_le_mul_of_nonneg_left (hTbound.trans
    (mul_le_mul_of_nonneg_left hRcap hslotnonneg)) (val_pos h.weight_pos.1 h.weight_pos.2).le
  rw [cap_val hx3 h.slots_nodup]
  calc
    _ ≤ s.w.val * ((∏ p ∈ O, BW (max (x + 1) (2 * p - 1))) * (BW (x + 1) ^ s.b * (mt x).val)) := hfinal
    _ = _ := by ring
private theorem prime_list_pos (l : List Nat) (hl : ∀ c ∈ l, c.Prime) :
    0 < l.prod := by
  induction l with
  | nil => simp
  | cons c l ih =>
    exact Nat.mul_pos (hl c (by simp)).pos (ih (fun q hq => hl q (by simp [hq])))
private theorem prime_list_fact (l : List Nat) (hn : l.Nodup)
    (hl : ∀ c ∈ l, c.Prime) (q : Nat) :
    l.prod.factorization q = if q ∈ l then 1 else 0 := by
  induction l with
  | nil => simp
  | cons c l ih =>
    have hc := hl c (by simp)
    have htl : ∀ a ∈ l, a.Prime := fun a ha => hl a (by simp [ha])
    have hnd := List.nodup_cons.mp hn
    rw [List.prod_cons, Nat.factorization_mul hc.ne_zero (prime_list_pos l htl).ne',
      Finsupp.add_apply, ih hnd.2 htl, hc.factorization, Finsupp.single_apply]
    by_cases hqc : q = c
    · subst q
      simp [hnd.1]
    · simp [hqc, Ne.symm hqc]
private theorem form_fact (l : List Nat) (hn : l.Nodup)
    (hl : ∀ c ∈ l, c.Prime) (k j q : Nat) :
    (2^k * 5^j * l.prod).factorization q =
      (if q = 2 then k else 0) + (if q = 5 then j else 0) +
        (if q ∈ l then 1 else 0) := by
  have h2 : (2:Nat)^k ≠ 0 := by positivity
  have h3 : (5:Nat)^j ≠ 0 := by positivity
  rw [Nat.factorization_mul (mul_ne_zero h2 h3) (prime_list_pos l hl).ne',
    Nat.factorization_mul h2 h3, Finsupp.add_apply, Finsupp.add_apply,
    prime_list_fact l hn hl]
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    Nat.prime_two.factorization, Nat.prime_five.factorization, Finsupp.single_apply]
  by_cases hq2 : q = 2 <;> by_cases hq3 : q = 5 <;> simp_all [eq_comm]
private theorem least_children {s : St} {T : Finset Nat} (h : Valid cfg s T)
    {p : Nat} (hp : p ∈ T) (hmin : ∀ r ∈ T, p ≤ r)
    {c : Nat} (hc : c.Prime) (hc2 : c ≠ 2) (hc3 : c ≠ 5) (hd : c ∣ p+1) :
    c ∈ s.slots := by
  rcases Finset.mem_union.mp (h.children p hp c hc hc2 hc3 hd) with ho | ht
  · exact List.mem_toFinset.mp ho
  · have hlt := child_lt (h.future_prime p hp).1
      (by have := (h.future_prime p hp).2.1; omega) hc hc2 hd
    exact False.elim ((not_lt_of_ge (hmin c ht)) hlt)
private theorem least_dvd {s : St} {T : Finset Nat} (h : Valid cfg s T)
    {p : Nat} (hp : p ∈ T) (hmin : ∀ r ∈ T, p ≤ r) (hhi : p+1 ≤ 2^cfg.K) :
    p+1 ∣ 2^cfg.K * 5^s.b * s.slots.prod := by
  have hpr : ∀ c ∈ s.slots, c.Prime := fun c hc => (h.slots_prime c hc).1
  have h0 : 2^cfg.K * 5^s.b * s.slots.prod ≠ 0 :=
    mul_ne_zero (by positivity) (prime_list_pos s.slots hpr).ne'
  apply (Nat.factorization_prime_le_iff_dvd (by omega : p+1 ≠ 0) h0).mp
  intro q hq
  rw [form_fact s.slots h.slots_nodup hpr]
  by_cases hq2 : q = 2
  · subst q
    have hbound := Nat.factorization_le_of_le_pow hhi
    simp only [if_true, show (2:Nat) ≠ 5 by decide, if_false, add_zero]
    exact hbound.trans (Nat.le_add_right _ _)
  · by_cases hq3 : q = 5
    · subst q
      have hbound : (p+1).factorization 5 ≤ s.b :=
        (Finset.single_le_sum (f := fun p => (p+1).factorization 5)
          (fun _ _ => Nat.zero_le _) hp).trans (budget_sum h)
      simp only [show (5:Nat) ≠ 2 by decide, if_false, if_true, zero_add]
      exact hbound.trans (Nat.le_add_right _ _)
    · simp only [if_neg hq2, if_neg hq3, zero_add]
      by_cases hd : q ∣ p+1
      · have hm := least_children h hp hmin hq hq2 hq3 hd
        rw [if_pos hm]
        have hs := h.square_free_supply p hp q hq hq2 hq3
        rw [← pow_two, hq.pow_dvd_iff_le_factorization (by omega)] at hs
        omega
      · rw [Nat.factorization_eq_zero_of_not_dvd hd]
        exact Nat.zero_le _
private theorem edge_shape {s : St} {e : Edge} (hs : shape s e = true) :
    1 ≤ e.k ∧ e.j ≤ s.b ∧ e.consumed.Nodup ∧
    (∀ c ∈ e.consumed, c ∈ s.slots) ∧
    e.p+1 = 2^e.k * 5^e.j * e.consumed.prod := by
  simp only [shape, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    and_assoc] at hs
  rcases hs with ⟨hk,hj,hn,hsub,he⟩
  exact ⟨hk,hj,hn,fun c hc => by simpa using hsub c hc,he⟩
private theorem next_slots_mem {s : St} {e : Edge} {c : Nat} :
    c ∈ (next s e).slots ↔
      (c ∈ s.slots ∧ c ∉ e.consumed) ∨ c = e.p := by
  simp [next,List.mem_filter]
private theorem advance {s : St} {T : Finset Nat} (h : Valid cfg s T)
    {e : Edge} (hp : e.p ∈ T) (hmin : ∀ r ∈ T, e.p ≤ r)
    (hs : shape s e = true) : Valid cfg (next s e) (T.erase e.p) := by
  classical
  obtain ⟨hk,hj,hn,hsub,he⟩ := edge_shape hs
  have hpp := h.future_prime e.p hp
  have hcons : ∀ c ∈ e.consumed, c.Prime ∧ 7 ≤ c ∧ (c ≤ s.last ∨ c ∈ cfg.fixed) :=
    fun c hc => h.slots_prime c (hsub c hc)
  have hjexact : (e.p+1).factorization 5 = e.j := by
    rw [he, form_fact e.consumed hn (fun c hc => (hcons c hc).1)]
    have h3 : 5 ∉ e.consumed := fun hc => by have := (hcons 5 hc).2.1; omega
    simp [h3]
  have hdcons : ∀ c ∈ e.consumed, c ∣ e.p+1 := by
    intro c hc
    have hc' := hcons c hc
    have hc2 : c ≠ 2 := by omega
    have hc3 : c ≠ 5 := by omega
    apply (hc'.1.dvd_iff_one_le_factorization (by omega)).mpr
    rw [he, form_fact e.consumed hn (fun c hc => (hcons c hc).1)]
    simp [hc2,hc3,hc]
  have hnewnodup : (next s e).slots.Nodup := by
    let l := s.slots.filter (fun c => !(e.consumed.contains c))
    have hl : l.Nodup := List.Nodup.filter _ h.slots_nodup
    have hnp : e.p ∉ l := by
      intro hm
      have ho : e.p ∈ s.slots := (List.mem_filter.mp hm).1
      rcases (h.slots_prime e.p ho).2.2 with hle | hm
      · omega
      · exact h.excluded e.p hp hm
    change (l ++ [e.p]).Nodup
    apply List.nodup_append.mpr
    refine ⟨hl,by simp,?_⟩
    intro a ha b hb hab
    have hb' : b = e.p := by simpa using hb
    exact hnp ((hab.trans hb') ▸ ha)
  have hnextprime : ∀ r ∈ T.erase e.p, r.Prime ∧ 7 ≤ r ∧ e.p < r := by
    intro r hr
    obtain ⟨hne,hrT⟩ := Finset.mem_erase.mp hr
    have hr' := h.future_prime r hrT
    exact ⟨hr'.1,hr'.2.1,lt_of_le_of_ne (hmin r hrT) (Ne.symm hne)⟩
  have hweight : (next s e).w.val * (∏ r ∈ T.erase e.p, AW r) =
      s.w.val * ∏ r ∈ T, AW r := by
    change (s.w.mul (aWeight e.p)).val * _ = _
    rw [val_mul, val_a (by omega), mul_assoc, ← Finset.mul_prod_erase T AW hp]
  refine ⟨?_,hnewnodup,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change 3 ≤ e.p
    omega
  · intro c hc
    rcases next_slots_mem.mp hc with ⟨ho,_⟩ | rfl
    · obtain ⟨hpr,h5,hle⟩ := h.slots_prime c ho
      exact ⟨hpr,h5,hle.imp_left (by intro hl; change c ≤ e.p; omega)⟩
    · exact ⟨hpp.1,hpp.2.1,Or.inl le_rfl⟩
  · exact hnextprime
  · intro r hr c hc hc2 hc3 hd
    have hrT := Finset.mem_of_mem_erase hr
    have hrne := Finset.ne_of_mem_erase hr
    rcases Finset.mem_union.mp (h.children r hrT c hc hc2 hc3 hd) with ho | ht
    · apply Finset.mem_union.mpr
      left
      apply List.mem_toFinset.mpr
      apply next_slots_mem.mpr
      left
      refine ⟨List.mem_toFinset.mp ho,?_⟩
      intro hccons
      exact hrne (h.unique_supply r hrT e.p hp c hc hc2 hc3 hd (hdcons c hccons))
    · by_cases hcp : c = e.p
      · subst c
        apply Finset.mem_union.mpr
        left
        apply List.mem_toFinset.mpr
        apply next_slots_mem.mpr
        right
        exact rfl
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_erase.mpr ⟨hcp,ht⟩))
  · intro r hr r' hr' c hc hc2 hc3 hd hd'
    exact h.unique_supply r (Finset.mem_of_mem_erase hr) r' (Finset.mem_of_mem_erase hr') c hc hc2 hc3 hd hd'
  · intro r hr c hc hc2 hc3
    exact h.square_free_supply r (Finset.mem_of_mem_erase hr) c hc hc2 hc3
  · intro r hr
    exact h.excluded r (Finset.mem_of_mem_erase hr)
  · intro hbad
    have h0 : (∏ r ∈ T.erase e.p, (r+1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun r _ => by omega)
    change 5^(s.b-e.j+1) ∣ ∏ r ∈ T.erase e.p, (r+1) at hbad
    have hf := (Nat.prime_five.pow_dvd_iff_le_factorization h0).mp hbad
    have hall := budget_sum h
    rw [Nat.factorization_prod_apply (fun r _ => by omega)] at hf
    rw [← Finset.add_sum_erase T (fun r => (r+1).factorization 5) hp, hjexact] at hall
    omega
  · change 0 < s.w.n*(e.p+1) ∧ 0 < s.w.d*e.p
    exact ⟨Nat.mul_pos h.weight_pos.1 (by omega),Nat.mul_pos h.weight_pos.2 (by omega)⟩
  · change cfg.lower.val ≤ (next s e).w.val * ∏ r ∈ T.erase e.p, AW r
    rw [hweight]
    exact h.weight_lo
  · change (next s e).w.val * (∏ r ∈ T.erase e.p, AW r) < cfg.upper.val
    rw [hweight]
    exact h.weight_hi
theorem rulesViable (cfg : Cfg) : Rules cfg (Viable cfg) := by
  classical
  constructor
  · intro s hck hv
    obtain ⟨T,h⟩ := hv
    simp only [checkPrune, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hck
    have hlt := (ltL_iff (cfg := cfg) (cap_den h.last_ge h.weight_pos.2)).mp hck.2.2.2.2
    have hcap := sharp_sound h (le_refl _) (fun p hp => (h.future_prime p hp).2.2)
    exact (not_lt_of_ge (h.weight_lo.trans hcap)) hlt
  · intro s lo hi es hck hclosed hv
    obtain ⟨T,h⟩ := hv
    simp only [checkBranch, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hck
    rcases hck with ⟨hx,hd,hn,hlo,hhi,hhiK,hw,hloCheck,hhiCheck,hcand,hshape⟩
    have hwlt := (ltL_iff (cfg := cfg) h.weight_pos.2).mp hw
    have hT : T.Nonempty := by
      by_contra hne
      have hzero : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have hWL := h.weight_lo
      rw [hzero, Finset.prod_empty, mul_one] at hWL
      exact (not_lt_of_ge hWL) hwlt
    let p := T.min' hT
    have hp : p ∈ T := Finset.min'_mem T hT
    have hmin : ∀ r ∈ T, p ≤ r := fun r hr => Finset.min'_le T r hr
    obtain ⟨hppPrime,hpp5,hppLast⟩ := h.future_prime p hp
    have hwpos := val_pos h.weight_pos.1 h.weight_pos.2
    have hweight : s.w.val * AW p ≤ s.w.val * ∏ r ∈ T, AW r := by
      rw [← Finset.mul_prod_erase T AW hp]
      apply mul_le_mul_of_nonneg_left _ hwpos.le
      have hh := weight_prod_ge (T.erase p)
      nlinarith [mul_nonneg (aw_pos p).le (sub_nonneg.mpr hh)]
    have hltU : s.w.val * AW p < cfg.upper.val := hweight.trans_lt h.weight_hi
    have hplo : lo < p := by
      rcases (Bool.or_eq_true_eq_eq_true_or_eq_true _ _).mp hloCheck with he | he
      · have he' : lo = s.last := by simpa using he
        omega
      · have hnlt : ltU cfg (s.w.mul (aWeight lo)) ≠ true := by
          intro hh
          simp [hh] at he
        have hlo0 : 0 < lo := by omega
        have hloDen : 0 < (s.w.mul (aWeight lo)).d :=
          Nat.mul_pos h.weight_pos.2 hlo0
        have hge : cfg.upper.val ≤ s.w.val * AW lo := by
          by_contra! hlt
          apply hnlt
          apply (ltU_iff (cfg := cfg) hloDen).mpr
          rw [val_mul,val_a hlo0]
          exact hlt
        by_contra! hple
        have hl := mul_le_mul_of_nonneg_left (aw_anti (by omega : 0 < p) hple) hwpos.le
        exact (not_lt_of_ge (hge.trans hl)) hltU
    have hphi : p ≤ hi := by
      by_contra! hlt
      have hcap := sharp_sound h hhi (fun r hr => lt_of_lt_of_le hlt (hmin r hr))
      have hlt' := (ltL_iff (cfg := cfg) (cap_den (by omega : 3 ≤ hi) h.weight_pos.2)).mp hhiCheck
      exact (not_lt_of_ge (h.weight_lo.trans hcap)) hlt'
    have hdiv := least_dvd h hp hmin (by omega : p+1 ≤ 2^cfg.K)
    have hraw : p ∈ cand cfg s lo hi :=
      FiveEvent.candidate_of_prime_dvd h.slots_nodup
        (fun c hc => ⟨(h.slots_prime c hc).1,(h.slots_prime c hc).2.1⟩)
        hppPrime hpp5 hplo hphi hdiv
    have hdpos : 0 < (s.w.mul (aWeight p)).d :=
      Nat.mul_pos h.weight_pos.2 (by omega : 0 < p)
    have hpass : ltU cfg (s.w.mul (aWeight p)) = true := by
      apply (ltU_iff (cfg := cfg) hdpos).mpr
      rw [val_mul,val_a (by omega)]
      exact hltU
    have hskip : skip cfg s p = false := by
      simp [skip,h.excluded p hp,hpass]
    have hpcand : p ∈ es.map Edge.p :=
      FiveEvent.cover_prime hcand hraw hppPrime hskip
        (fun q hq => FiveEvent.autoReject_sound hq)
    obtain ⟨e,he,hep⟩ := List.mem_map.mp hpcand
    have hp' : e.p ∈ T := by rw [hep]; exact hp
    have hm' : ∀ r ∈ T, e.p ≤ r := fun r hr => by rw [hep]; exact hmin r hr
    exact hclosed e he ⟨T.erase e.p, advance h hp' hm' ((List.all_eq_true.mp hshape) e he)⟩
end FiveLarge
namespace FivePreorder
open FiveLarge
def Closed (V : St → Prop) (ss : List St) : Prop :=
  ∀ s ∈ ss, ¬ V s
theorem closed_nil (V : St → Prop) : Closed V [] := by
  intro s hs
  simp at hs
theorem closed_cons {V : St → Prop} {s : St} {ss : List St}
    (h : ¬ V s) (hs : Closed V ss) : Closed V (s::ss) := by
  intro q hq
  rcases List.mem_cons.mp hq with he | he
  · subst q
    exact h
  · exact hs q he
inductive Step where
  | ref
  | node (lo hi : Nat) (es : List Edge)
def check (cfg : Cfg) : List Step → List St → List St → Bool
  | [], refs, goals => decide (refs=[] ∧ goals=[])
  | _::_, _, [] => false
  | .ref::_, [], _::_ => false
  | .ref::rest, r::rs, s::ss =>
    if s=r then check cfg rest rs ss else false
  | .node lo hi es::rest, refs, s::ss =>
    checkBranch cfg s lo hi es &&
      check cfg rest refs (es.map (next s) ++ ss)
theorem check_sound {cfg : Cfg} {V : St → Prop} (r : Rules cfg V)
    (steps : List Step) (refs goals : List St)
    (h : check cfg steps refs goals = true)
    (hr : Closed V refs) : Closed V goals := by
  induction steps generalizing refs goals with
  | nil =>
    have he : refs=[] ∧ goals=[] := decide_eq_true_eq.mp h
    rw [he.2]
    exact closed_nil _
  | cons step rest ih =>
    cases goals with
    | nil => simp [check] at h
    | cons s ss =>
      cases step with
      | ref =>
        cases refs with
        | nil => simp [check] at h
        | cons t ts =>
          by_cases he : s=t
          · have hrest : check cfg rest ts ss = true := by
              simpa [check,he] using h
            have ht : ¬ V t := hr t (by simp)
            have hts : Closed V ts := fun q hq => hr q (List.mem_cons_of_mem _ hq)
            exact closed_cons (he.symm ▸ ht) (ih ts ss hrest hts)
          · simp [check,he] at h
      | node lo hi es =>
        have hboth : (checkBranch cfg s lo hi es &&
            check cfg rest refs (es.map (next s) ++ ss)) = true := h
        obtain ⟨hb,hrest⟩ := (Bool.and_eq_true_eq_eq_true_and_eq_true _ _).mp hboth
        have hall := ih refs (es.map (next s) ++ ss) hrest hr
        have hchildren : ∀ e ∈ es, ¬ V (next s e) := by
          intro e he
          exact hall (next s e) (List.mem_append.mpr
            (Or.inl (List.mem_map.mpr ⟨e,he,rfl⟩)))
        have htail : Closed V ss := fun q hq =>
          hall q (List.mem_append.mpr (Or.inr hq))
        exact closed_cons (r.branch s lo hi es hb hchildren) htail
theorem close_chunk (cfg : Cfg) (root : St) (steps : List Step) (refs : List St)
    (h : check cfg steps refs [root] = true)
    (hr : Closed (Viable cfg) refs) : ¬ Viable cfg root :=
  check_sound (rulesViable cfg) steps refs [root] h hr root (by simp)
end FivePreorder
namespace FiveLarge
def fiveCfg (fixed : List Nat) : Cfg :=
  ⟨⟨62499999999999999999999999687,31300000000000000000000000000⟩, ⟨625,313⟩,60,fixed,by decide,by decide⟩
def fiveRoot (fixed slots : List Nat) (b : Nat) : St :=
  ⟨3,slots,b,⟨(fixed.map (·+1)).prod,fixed.prod⟩⟩
end FiveLarge

namespace FiveBridge
open Finset FiveLarge
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

abbrev Balance (a : ℕ) (P : Finset ℕ) : Prop :=
  (2 ^ a + 1) * (1 + 5 ^ 4) * (∏ p ∈ P, (p+1)) = 2 ^ (a+1) * 5 ^ 4 * ∏ p ∈ P, p

structure Family (P : Finset ℕ) (q : ℕ) : Prop where
  prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  five_out : 5 ∉ P
  supplier : q ∈ P
  seed : 313 ∈ P
  child : ∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 5 → c ∣ p + 1 → c ∈ P
  unique : ∀ {p r c : ℕ}, p ∈ P → r ∈ P → c.Prime → c ≠ 2 → c ≠ 5 →
    c ∣ p+1 → c ∣ r+1 → p=r
  square : ∀ {p c : ℕ}, p ∈ P → c.Prime → c ≠ 2 → c ≠ 5 → ¬ c*c ∣ p+1
  seed_used : ∀ p ∈ P, ¬ 313 ∣ p+1
  supplier_only : ∀ p ∈ P, 3 ∣ p+1 → p=q
  budget : ¬ 5^4 ∣ ∏ p ∈ P, (p+1)
  weight : (fiveCfg []).lower.val ≤ ∏ p ∈ P, (1+1/(p:ℚ)) ∧
    (∏ p ∈ P, (1+1/(p:ℚ))) < (fiveCfg []).upper.val

set_option maxRecDepth 4096 in
theorem family {a q : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (h5 : 5 ∉ P) (hq : q ∈ P) (hq3 : 3 ∣ q+1) (E : Balance a P)
    (ha : 128 ≤ a) (hmod : a % 4 = 2) : Family P q := by
  classical
  obtain ⟨ch, _, un, _, _, sq, seed, used⟩ := facts hP hK54 E
  refine ⟨hP, h5, hq, seed 313 (by norm_num) (by decide) (by decide) (by norm_num),
    fun hp hc h2 h5' hd => ch _ hc h2 (by simpa using h5') _ hp hd,
    fun hp hr hc h2 h5' hd he => un _ hc h2 (by simpa using h5') _ hp _ hr hd he,
    fun hp hc h2 h5' => sq _ hc h2 (by simpa using h5') _ hp,
    used 313 (by norm_num) (by decide) (by decide) (by norm_num),
    fun p hp hd => un 3 (by decide) (by decide) (by decide) p hp q hq hd hq3, ?_, ?_⟩
  · have d : 5 ∣ 2^a+1 := by
      have ht := one_add_pow_dvd_of_odd_mul (z:=2) (e0:=2) hmod
      simpa only [Nat.add_comm 1, show (2:ℕ)^2+1=5 by decide] using ht
    intro hpow
    apply kill_v5 hP h5 E d (Finset.Subset.refl P)
    obtain ⟨t, ht⟩ := hpow
    exact ⟨(1+5^4)*t, by rw [ht]; ring⟩
  · have hprod : 0 < ∏ p ∈ P, (p : ℚ) :=
      Finset.prod_pos (fun p hp => by exact_mod_cast (hP p hp).1.pos)
    have hfac : (∏ p ∈ P, (1+1/(p:ℚ))) =
        (∏ p ∈ P, ((p:ℚ)+1)) / ∏ p ∈ P, (p:ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl (fun p hp => ?_)
      have hn : (p:ℚ) ≠ 0 := by exact_mod_cast (hP p hp).1.ne_zero
      field_simp
    have ht : 0 < (2:ℚ)^a + 1 := by positivity
    have hc := congrArg (Nat.cast : ℕ → ℚ) E
    push_cast at hc
    rw [pow_succ] at hc
    have eq : (∏ p ∈ P, (1+1/(p:ℚ))) =
        (625/313:ℚ)*(2:ℚ)^a/((2:ℚ)^a+1) := by
      rw [hfac]
      field_simp [hprod.ne', ht.ne']
      norm_num at hc ⊢
      nlinarith only [hc]
    rw [eq]
    have hl : (2:ℚ)^128 ≤ 2^a := pow_le_pow_right₀ (by norm_num) ha
    constructor
    · rw [le_div_iff₀ ht]
      norm_num [fiveCfg, Frac.val] at hl ⊢
      linarith
    · rw [div_lt_iff₀ ht]
      norm_num [fiveCfg, Frac.val]
      <;> linarith

def seedCheck (f s : List ℕ) (b : ℕ) : Bool :=
  decide f.Nodup && decide s.Nodup && f.contains 3 &&
  s.all (fun c => decide (7 ≤ c) && f.contains c) &&
  f.all (fun c => s.contains c || c == 313 || f.any (fun p => decide (c ∣ p+1))) &&
  decide (b ≤ 3 ∧ 5^(3-b) ∣ (f.map (·+1)).prod)

theorem weight_list (f : List ℕ) (good : f.Nodup) (pos : ∀ c ∈ f, 0<c) :
    (((f.map (fun p : ℕ => p+1)).prod : ℕ) : ℚ) / (f.prod:ℚ) = ∏ p ∈ f.toFinset, (1+1/(p:ℚ)) := by
  induction f with
  | nil => simp
  | cons p f ih =>
    obtain ⟨hout, hn⟩ := List.nodup_cons.mp good
    have hp : 0 < p := pos p (by simp)
    have ht : ∀ c ∈ f, 0<c := fun c hc => pos c (by simp [hc])
    have hd : f.prod ≠ 0 := List.prod_ne_zero (fun h => by have := ht 0 h; omega)
    rw [List.toFinset_cons, Finset.prod_insert (by simpa using hout), ← ih hn ht]
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hp' : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne'
    have hd' : (f.prod:ℚ) ≠ 0 := by exact_mod_cast hd
    field_simp
    <;> ring

theorem start {P : Finset ℕ} {q b : ℕ} {f s : List ℕ} (fam : Family P q)
    (hcheck : seedCheck f s b = true) (hf : f.toFinset ⊆ P) :
    Viable (fiveCfg f) (fiveRoot f s b) := by
  classical
  simp only [seedCheck, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem,
    List.all_eq_true, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hcheck
  obtain ⟨⟨⟨⟨⟨hn, hs⟩, h3⟩, sub⟩, cover⟩, hb, hd⟩ := hcheck
  let T := P \ f.toFinset
  have memT {p : ℕ} (hp : p ∈ T) := Finset.mem_sdiff.mp hp
  have memF (p : ℕ) (hp : p ∈ f) : p ∈ P := hf (List.mem_toFinset.mpr hp)
  have pos (p : ℕ) (hp : p ∈ f) : 0 < p := (fam.prime p (memF p hp)).1.pos
  have hpw : 0 < f.prod := List.prod_pos pos
  have hmw : 0 < (f.map (·+1)).prod := List.prod_pos (fun x hx => by
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx; omega)
  have hw : (fiveRoot f s b).w.val * ∏ p ∈ T, (1+1/(p:ℚ)) = ∏ p ∈ P, (1+1/(p:ℚ)) := by
    rw [show (fiveRoot f s b).w.val = _ from weight_list f hn pos, mul_comm]
    exact Finset.prod_sdiff hf
  refine ⟨T, ?_, hs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨hmw,hpw⟩, ?_, ?_⟩
  · exact le_rfl
  · intro c hc
    obtain ⟨hge, hcf⟩ := sub c hc
    exact ⟨(fam.prime c (memF c hcf)).1,hge,Or.inr hcf⟩
  · intro p hp
    obtain ⟨hpp,h2⟩ := fam.prime p (memT hp).1
    have h3p : p ≠ 3 := fun e => (memT hp).2 (e ▸ List.mem_toFinset.mpr h3)
    have h5p : p ≠ 5 := fun e => fam.five_out (e ▸ (memT hp).1)
    have hp7 : 7 ≤ p := by
      by_contra! h
      have hp2 := hpp.two_le
      have : p=4 ∨ p=6 := by omega
      rcases this with rfl | rfl <;> norm_num at hpp
    exact ⟨hpp,hp7,by change 3<p; omega⟩
  · intro p hp c hc h2 h5 hdiv
    have hcP := fam.child (memT hp).1 hc h2 h5 hdiv
    by_cases hcf : c ∈ f
    · rcases cover c hcf with (hcs | hseed) | ⟨r,hr,hd'⟩
      · exact Finset.mem_union_left _ (List.mem_toFinset.mpr hcs)
      · subst c; exact (fam.seed_used p (memT hp).1 hdiv).elim
      · have he := fam.unique (memT hp).1 (memF r hr) hc h2 h5 hdiv hd'
        exact ((memT hp).2 (he ▸ List.mem_toFinset.mpr hr)).elim
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hcP, by simpa using hcf⟩)
  · intro p hp r hr c hc h2 h5 d e
    exact fam.unique (memT hp).1 (memT hr).1 hc h2 h5 d e
  · intro p hp c hc h2 h5
    exact fam.square (memT hp).1 hc h2 h5
  · intro p hp
    exact fun h => (memT hp).2 (List.mem_toFinset.mpr h)
  · intro dv
    apply fam.budget
    change 5^(b+1) ∣ ∏ p ∈ P \ f.toFinset, (p+1) at dv
    have de : (f.map (·+1)).prod = ∏ p ∈ f.toFinset, (p+1) := by
      rw [List.prod_toFinset _ hn]
    rw [de] at hd
    have prod := Nat.mul_dvd_mul dv hd
    rw [← pow_add, show b+1+(3-b)=4 by omega, Finset.prod_sdiff hf] at prod
    exact prod
  · rw [hw]; exact fam.weight.1
  · rw [hw]; exact fam.weight.2

end FiveBridge

namespace FiveLarge
open FivePreorder
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def steps41 : List Step := [
.node 3 33 [⟨19,2,1,[]⟩,⟨31,5,0,[]⟩],
.node 19 31 [⟨31,5,0,[]⟩],
.node 31 60 [⟨37,1,0,[19]⟩],
.node 37 85 [⟨61,1,0,[31]⟩,⟨73,1,0,[37]⟩],
.node 61 91 [⟨73,1,0,[37]⟩],
.node 73 104 [],
.node 73 86 [],
.node 31 34 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem closed_41 : ¬ Viable (fiveCfg [3,7,41,79,157,313]) (fiveRoot [3,7,41,79,157,313] [41] 2) :=
  close_chunk (fiveCfg [3,7,41,79,157,313]) (fiveRoot [3,7,41,79,157,313] [41] 2) steps41 [] (by decide +kernel) (closed_nil _)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def steps83 : List Step := [
.node 3 27 [⟨19,2,1,[]⟩],
.node 19 31 [⟨31,5,0,[]⟩],
.node 31 44 [⟨37,1,0,[19]⟩],
.node 37 52 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem closed_83 : ¬ Viable (fiveCfg [3,7,79,83,157,313]) (fiveRoot [3,7,79,83,157,313] [83] 2) :=
  close_chunk (fiveCfg [3,7,79,83,157,313]) (fiveRoot [3,7,79,83,157,313] [83] 2) steps83 [] (by decide +kernel) (closed_nil _)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def steps113 : List Step := [
.node 3 8 [⟨7,3,0,[]⟩],
.node 7 31 [⟨13,1,0,[7]⟩,⟨31,5,0,[]⟩],
.node 13 44 [⟨31,5,0,[]⟩],
.node 31 106 [⟨61,1,0,[31]⟩,⟨103,3,0,[13]⟩],
.node 61 129 [⟨103,3,0,[13]⟩,⟨127,7,0,[]⟩],
.node 103 128 [⟨127,7,0,[]⟩],
.node 127 190 [],
.node 127 150 [],
.node 103 109 [],
.node 31 40 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem closed_113 : ¬ Viable (fiveCfg [3,19,79,113,157,313]) (fiveRoot [3,19,79,113,157,313] [113] 1) :=
  close_chunk (fiveCfg [3,19,79,113,157,313]) (fiveRoot [3,19,79,113,157,313] [113] 1) steps113 [] (by decide +kernel) (closed_nil _)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def steps167 : List Step := [
.node 3 25 [⟨19,2,1,[]⟩],
.node 19 31 [⟨31,5,0,[]⟩],
.node 31 38 [⟨37,1,0,[19]⟩],
.node 37 39 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem closed_167 : ¬ Viable (fiveCfg [3,7,79,157,167,313]) (fiveRoot [3,7,79,157,167,313] [167] 2) :=
  close_chunk (fiveCfg [3,7,79,157,167,313]) (fiveRoot [3,7,79,157,167,313] [167] 2) steps167 [] (by decide +kernel) (closed_nil _)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def steps227 : List Step := [
.node 3 8 [⟨7,3,0,[]⟩],
.node 7 31 [⟨13,1,0,[7]⟩,⟨31,5,0,[]⟩],
.node 13 42 [⟨31,5,0,[]⟩],
.node 31 94 [⟨61,1,0,[31]⟩],
.node 61 122 [⟨103,3,0,[13]⟩],
.node 103 128 [⟨127,7,0,[]⟩],
.node 127 134 [],
.node 31 38 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem closed_227 : ¬ Viable (fiveCfg [3,19,79,157,227,313]) (fiveRoot [3,19,79,157,227,313] [227] 1) :=
  close_chunk (fiveCfg [3,19,79,157,227,313]) (fiveRoot [3,19,79,157,227,313] [227] 1) steps227 [] (by decide +kernel) (closed_nil _)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def steps311 : List Step := [
.node 5 31 [⟨19,2,1,[]⟩,⟨31,5,0,[]⟩],
.node 19 40 [⟨31,5,0,[]⟩,⟨37,1,0,[19]⟩],
.node 31 88 [⟨37,1,0,[19]⟩,⟨61,1,0,[31]⟩],
.node 37 127 [⟨61,1,0,[31]⟩,⟨73,1,0,[37]⟩,⟨127,7,0,[]⟩],
.node 61 152 [⟨73,1,0,[37]⟩,⟨127,7,0,[]⟩],
.node 73 223 [⟨127,7,0,[]⟩],
.node 127 412 [],
.node 127 238 [],
.node 73 131 [⟨127,7,0,[]⟩],
.node 127 214 [],
.node 127 150 [],
.node 61 114 [],
.node 37 43 [],
.node 31 46 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem closed_311 : ¬ Viable (fiveCfg [3,7,13,79,157,311,313]) (fiveRoot [3,7,13,79,157,311,313] [311] 2) :=
  close_chunk (fiveCfg [3,7,13,79,157,311,313]) (fiveRoot [3,7,13,79,157,311,313] [311] 2) steps311 [] (by decide +kernel) (closed_nil _)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def steps389 : List Step := [
.node 5 22 [⟨19,2,1,[]⟩],
.node 19 31 [⟨31,5,0,[]⟩],
.node 31 54 [⟨37,1,0,[19]⟩],
.node 37 92 [⟨61,1,0,[31]⟩,⟨73,1,0,[37]⟩],
.node 61 129 [⟨73,1,0,[37]⟩,⟨127,7,0,[]⟩],
.node 73 131 [⟨127,7,0,[]⟩],
.node 127 293 [],
.node 127 150 [],
.node 73 127 [⟨127,7,0,[]⟩],
.node 127 127 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem closed_389 : ¬ Viable (fiveCfg [3,7,13,79,157,313,389]) (fiveRoot [3,7,13,79,157,313,389] [389] 1) :=
  close_chunk (fiveCfg [3,7,13,79,157,313,389]) (fiveRoot [3,7,13,79,157,313,389] [389] 1) steps389 [] (by decide +kernel) (closed_nil _)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def steps419 : List Step := [
.node 3 12 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem closed_419 : ¬ Viable (fiveCfg [3,7,79,157,313,419]) (fiveRoot [3,7,79,157,313,419] [419] 1) :=
  close_chunk (fiveCfg [3,7,79,157,313,419]) (fiveRoot [3,7,79,157,313,419] [419] 1) steps419 [] (by decide +kernel) (closed_nil _)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def steps443 : List Step := [
.node 3 9 [⟨7,3,0,[]⟩],
.node 7 31 [⟨13,1,0,[7]⟩,⟨31,5,0,[]⟩],
.node 13 52 [⟨31,5,0,[]⟩],
.node 31 139 [⟨61,1,0,[31]⟩,⟨103,3,0,[13]⟩,⟨127,7,0,[]⟩],
.node 61 140 [⟨103,3,0,[13]⟩,⟨127,7,0,[]⟩],
.node 103 167 [⟨127,7,0,[]⟩],
.node 127 317 [],
.node 127 222 [],
.node 103 128 [⟨127,7,0,[]⟩],
.node 127 166 [],
.node 127 142 [],
.node 31 46 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem closed_443 : ¬ Viable (fiveCfg [3,19,37,79,157,313,443]) (fiveRoot [3,19,37,79,157,313,443] [443] 1) :=
  close_chunk (fiveCfg [3,19,37,79,157,313,443]) (fiveRoot [3,19,37,79,157,313,443] [443] 1) steps443 [] (by decide +kernel) (closed_nil _)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def steps569 : List Step := [
.node 3 7 [⟨7,3,0,[]⟩],
.node 7 17 [⟨13,1,0,[7]⟩],
.node 13 32 [⟨31,5,0,[]⟩],
.node 31 52 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem closed_569 : ¬ Viable (fiveCfg [3,19,79,157,313,569]) (fiveRoot [3,19,79,157,313,569] [569] 0) :=
  close_chunk (fiveCfg [3,19,79,157,313,569]) (fiveRoot [3,19,79,157,313,569] [569] 0) steps569 [] (by decide +kernel) (closed_nil _)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def steps617 : List Step := [
.node 5 31 [⟨19,2,1,[]⟩,⟨31,5,0,[]⟩],
.node 19 43 [⟨31,5,0,[]⟩,⟨37,1,0,[19]⟩],
.node 31 100 [⟨37,1,0,[19]⟩,⟨61,1,0,[31]⟩],
.node 37 127 [⟨61,1,0,[31]⟩,⟨73,1,0,[37]⟩,⟨127,7,0,[]⟩],
.node 61 175 [⟨73,1,0,[37]⟩,⟨127,7,0,[]⟩],
.node 73 292 [⟨127,7,0,[]⟩],
.node 127 626 [⟨487,3,0,[61]⟩],
.node 487 638 [],
.node 127 317 [],
.node 73 168 [⟨127,7,0,[]⟩],
.node 127 269 [],
.node 127 174 [],
.node 61 129 [⟨127,7,0,[]⟩],
.node 127 134 [],
.node 37 50 [],
.node 31 50 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem closed_617 : ¬ Viable (fiveCfg [3,7,13,79,103,157,313,617]) (fiveRoot [3,7,13,79,103,157,313,617] [617] 2) :=
  close_chunk (fiveCfg [3,7,13,79,103,157,313,617]) (fiveRoot [3,7,13,79,103,157,313,617] [617] 2) steps617 [] (by decide +kernel) (closed_nil _)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def steps743 : List Step := [
.node 3 15 [⟨7,3,0,[]⟩],
.node 7 31 [⟨13,1,0,[7]⟩,⟨19,2,1,[]⟩],
.node 13 49 [⟨19,2,1,[]⟩],
.node 19 85 [⟨37,1,0,[19]⟩],
.node 37 127 [⟨73,1,0,[37]⟩,⟨103,3,0,[13]⟩,⟨127,7,0,[]⟩],
.node 73 127 [⟨103,3,0,[13]⟩,⟨127,7,0,[]⟩],
.node 103 141 [⟨127,7,0,[]⟩],
.node 127 269 [],
.node 127 190 [],
.node 103 128 [⟨127,7,0,[]⟩],
.node 127 158 [],
.node 127 134 [],
.node 19 40 [⟨37,1,0,[19]⟩],
.node 37 43 []
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem closed_743 : ¬ Viable (fiveCfg [3,31,79,157,313,743]) (fiveRoot [3,31,79,157,313,743] [743] 2) :=
  close_chunk (fiveCfg [3,31,79,157,313,743]) (fiveRoot [3,31,79,157,313,743] [743] 2) steps743 [] (by decide +kernel) (closed_nil _)
end FiveLarge

namespace FiveBridge
open Finset FiveLarge

private theorem case_17 {P : Finset ℕ} (fam : Family P 17) : False := by
  have h17 := fam.supplier
  exact fam.square h17 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_41 {P : Finset ℕ} (fam : Family P 41) : Viable (fiveCfg [3,7,41,79,157,313]) (fiveRoot [3,7,41,79,157,313] [41] 2) := by
  have h41 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h41 (by decide) (by decide) (by decide) (by decide)
  have h7 : 7 ∈ P := fam.child h41 (by norm_num) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h7,h41,h79,h157,h313⟩

private theorem case_53 {P : Finset ℕ} (fam : Family P 53) : False := by
  have h53 := fam.supplier
  exact fam.square h53 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_71 {P : Finset ℕ} (fam : Family P 71) : False := by
  have h71 := fam.supplier
  exact fam.square h71 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_83 {P : Finset ℕ} (fam : Family P 83) : Viable (fiveCfg [3,7,79,83,157,313]) (fiveRoot [3,7,79,83,157,313] [83] 2) := by
  have h83 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h83 (by decide) (by decide) (by decide) (by decide)
  have h7 : 7 ∈ P := fam.child h83 (by norm_num) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h7,h79,h83,h157,h313⟩

private theorem case_89 {P : Finset ℕ} (fam : Family P 89) : False := by
  have h89 := fam.supplier
  exact fam.square h89 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_101 {P : Finset ℕ} (fam : Family P 101) : False := by
  have h101 := fam.supplier
  have h17 : 17 ∈ P := fam.child h101 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 17 ≠ 101) (fam.supplier_only 17 h17 (by decide))

private theorem case_107 {P : Finset ℕ} (fam : Family P 107) : False := by
  have h107 := fam.supplier
  exact fam.square h107 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_113 {P : Finset ℕ} (fam : Family P 113) : Viable (fiveCfg [3,19,79,113,157,313]) (fiveRoot [3,19,79,113,157,313] [113] 1) := by
  have h113 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h113 (by decide) (by decide) (by decide) (by decide)
  have h19 : 19 ∈ P := fam.child h113 (by norm_num) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h19,h79,h113,h157,h313⟩

private theorem case_131 {P : Finset ℕ} (fam : Family P 131) : False := by
  have h131 := fam.supplier
  have h11 : 11 ∈ P := fam.child h131 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 11 ≠ 131) (fam.supplier_only 11 h11 (by decide))

private theorem case_137 {P : Finset ℕ} (fam : Family P 137) : False := by
  have h137 := fam.supplier
  have h23 : 23 ∈ P := fam.child h137 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 23 ≠ 137) (fam.supplier_only 23 h23 (by decide))

private theorem case_167 {P : Finset ℕ} (fam : Family P 167) : Viable (fiveCfg [3,7,79,157,167,313]) (fiveRoot [3,7,79,157,167,313] [167] 2) := by
  have h167 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h167 (by decide) (by decide) (by decide) (by decide)
  have h7 : 7 ∈ P := fam.child h167 (by norm_num) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h7,h79,h157,h167,h313⟩

private theorem case_173 {P : Finset ℕ} (fam : Family P 173) : False := by
  have h173 := fam.supplier
  have h29 : 29 ∈ P := fam.child h173 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 29 ≠ 173) (fam.supplier_only 29 h29 (by decide))

private theorem case_179 {P : Finset ℕ} (fam : Family P 179) : False := by
  have h179 := fam.supplier
  exact fam.square h179 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_197 {P : Finset ℕ} (fam : Family P 197) : False := by
  have h197 := fam.supplier
  exact fam.square h197 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_227 {P : Finset ℕ} (fam : Family P 227) : Viable (fiveCfg [3,19,79,157,227,313]) (fiveRoot [3,19,79,157,227,313] [227] 1) := by
  have h227 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h227 (by decide) (by decide) (by decide) (by decide)
  have h19 : 19 ∈ P := fam.child h227 (by norm_num) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h19,h79,h157,h227,h313⟩

private theorem case_233 {P : Finset ℕ} (fam : Family P 233) : False := by
  have h233 := fam.supplier
  exact fam.square h233 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_251 {P : Finset ℕ} (fam : Family P 251) : False := by
  have h251 := fam.supplier
  exact fam.square h251 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_257 {P : Finset ℕ} (fam : Family P 257) : False := by
  have h257 := fam.supplier
  have h43 : 43 ∈ P := fam.child h257 (by norm_num) (by decide) (by decide) (by decide)
  have h11 : 11 ∈ P := fam.child h43 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 11 ≠ 257) (fam.supplier_only 11 h11 (by decide))

private theorem case_263 {P : Finset ℕ} (fam : Family P 263) : False := by
  have h263 := fam.supplier
  have h11 : 11 ∈ P := fam.child h263 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 11 ≠ 263) (fam.supplier_only 11 h11 (by decide))

private theorem case_269 {P : Finset ℕ} (fam : Family P 269) : False := by
  have h269 := fam.supplier
  exact fam.square h269 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_281 {P : Finset ℕ} (fam : Family P 281) : False := by
  have h281 := fam.supplier
  have h47 : 47 ∈ P := fam.child h281 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 47 ≠ 281) (fam.supplier_only 47 h47 (by decide))

private theorem case_293 {P : Finset ℕ} (fam : Family P 293) : False := by
  have h293 := fam.supplier
  exact fam.square h293 (c:=7) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_311 {P : Finset ℕ} (fam : Family P 311) : Viable (fiveCfg [3,7,13,79,157,311,313]) (fiveRoot [3,7,13,79,157,311,313] [311] 2) := by
  have h311 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h311 (by decide) (by decide) (by decide) (by decide)
  have h13 : 13 ∈ P := fam.child h311 (by norm_num) (by decide) (by decide) (by decide)
  have h7 : 7 ∈ P := fam.child h13 (by norm_num) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h7,h13,h79,h157,h311,h313⟩

private theorem case_317 {P : Finset ℕ} (fam : Family P 317) : False := by
  have h317 := fam.supplier
  have h53 : 53 ∈ P := fam.child h317 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 53 ≠ 317) (fam.supplier_only 53 h53 (by decide))

private theorem case_347 {P : Finset ℕ} (fam : Family P 347) : False := by
  have h347 := fam.supplier
  have h29 : 29 ∈ P := fam.child h347 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 29 ≠ 347) (fam.supplier_only 29 h29 (by decide))

private theorem case_353 {P : Finset ℕ} (fam : Family P 353) : False := by
  have h353 := fam.supplier
  have h59 : 59 ∈ P := fam.child h353 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 59 ≠ 353) (fam.supplier_only 59 h59 (by decide))

private theorem case_359 {P : Finset ℕ} (fam : Family P 359) : False := by
  have h359 := fam.supplier
  exact fam.square h359 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_389 {P : Finset ℕ} (fam : Family P 389) : Viable (fiveCfg [3,7,13,79,157,313,389]) (fiveRoot [3,7,13,79,157,313,389] [389] 1) := by
  have h389 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h389 (by decide) (by decide) (by decide) (by decide)
  have h13 : 13 ∈ P := fam.child h389 (by norm_num) (by decide) (by decide) (by decide)
  have h7 : 7 ∈ P := fam.child h13 (by norm_num) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h7,h13,h79,h157,h313,h389⟩

private theorem case_401 {P : Finset ℕ} (fam : Family P 401) : False := by
  have h401 := fam.supplier
  have h67 : 67 ∈ P := fam.child h401 (by norm_num) (by decide) (by decide) (by decide)
  have h17 : 17 ∈ P := fam.child h67 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 17 ≠ 401) (fam.supplier_only 17 h17 (by decide))

private theorem case_419 {P : Finset ℕ} (fam : Family P 419) : Viable (fiveCfg [3,7,79,157,313,419]) (fiveRoot [3,7,79,157,313,419] [419] 1) := by
  have h419 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h419 (by decide) (by decide) (by decide) (by decide)
  have h7 : 7 ∈ P := fam.child h419 (by norm_num) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h7,h79,h157,h313,h419⟩

private theorem case_431 {P : Finset ℕ} (fam : Family P 431) : False := by
  have h431 := fam.supplier
  exact fam.square h431 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_443 {P : Finset ℕ} (fam : Family P 443) : Viable (fiveCfg [3,19,37,79,157,313,443]) (fiveRoot [3,19,37,79,157,313,443] [443] 1) := by
  have h443 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h443 (by decide) (by decide) (by decide) (by decide)
  have h37 : 37 ∈ P := fam.child h443 (by norm_num) (by decide) (by decide) (by decide)
  have h19 : 19 ∈ P := fam.child h37 (by norm_num) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h19,h37,h79,h157,h313,h443⟩

private theorem case_449 {P : Finset ℕ} (fam : Family P 449) : False := by
  have h449 := fam.supplier
  exact fam.square h449 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_461 {P : Finset ℕ} (fam : Family P 461) : False := by
  have h461 := fam.supplier
  have h11 : 11 ∈ P := fam.child h461 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 11 ≠ 461) (fam.supplier_only 11 h11 (by decide))

private theorem case_467 {P : Finset ℕ} (fam : Family P 467) : False := by
  have h467 := fam.supplier
  exact fam.square h467 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_491 {P : Finset ℕ} (fam : Family P 491) : False := by
  have h491 := fam.supplier
  have h41 : 41 ∈ P := fam.child h491 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 41 ≠ 491) (fam.supplier_only 41 h41 (by decide))

private theorem case_503 {P : Finset ℕ} (fam : Family P 503) : False := by
  have h503 := fam.supplier
  exact fam.square h503 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_509 {P : Finset ℕ} (fam : Family P 509) : False := by
  have h509 := fam.supplier
  have h17 : 17 ∈ P := fam.child h509 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 17 ≠ 509) (fam.supplier_only 17 h17 (by decide))

private theorem case_521 {P : Finset ℕ} (fam : Family P 521) : False := by
  have h521 := fam.supplier
  exact fam.square h521 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_557 {P : Finset ℕ} (fam : Family P 557) : False := by
  have h557 := fam.supplier
  exact fam.square h557 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_563 {P : Finset ℕ} (fam : Family P 563) : False := by
  have h563 := fam.supplier
  have h47 : 47 ∈ P := fam.child h563 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 47 ≠ 563) (fam.supplier_only 47 h47 (by decide))

private theorem case_569 {P : Finset ℕ} (fam : Family P 569) : Viable (fiveCfg [3,19,79,157,313,569]) (fiveRoot [3,19,79,157,313,569] [569] 0) := by
  have h569 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h569 (by decide) (by decide) (by decide) (by decide)
  have h19 : 19 ∈ P := fam.child h569 (by norm_num) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h19,h79,h157,h313,h569⟩

private theorem case_587 {P : Finset ℕ} (fam : Family P 587) : False := by
  have h587 := fam.supplier
  exact fam.square h587 (c:=7) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_593 {P : Finset ℕ} (fam : Family P 593) : False := by
  have h593 := fam.supplier
  exact fam.square h593 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_617 {P : Finset ℕ} (fam : Family P 617) : Viable (fiveCfg [3,7,13,79,103,157,313,617]) (fiveRoot [3,7,13,79,103,157,313,617] [617] 2) := by
  have h617 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h617 (by decide) (by decide) (by decide) (by decide)
  have h103 : 103 ∈ P := fam.child h617 (by norm_num) (by decide) (by decide) (by decide)
  have h13 : 13 ∈ P := fam.child h103 (by norm_num) (by decide) (by decide) (by decide)
  have h7 : 7 ∈ P := fam.child h13 (by norm_num) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h7,h13,h79,h103,h157,h313,h617⟩

private theorem case_641 {P : Finset ℕ} (fam : Family P 641) : False := by
  have h641 := fam.supplier
  have h107 : 107 ∈ P := fam.child h641 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 107 ≠ 641) (fam.supplier_only 107 h107 (by decide))

private theorem case_647 {P : Finset ℕ} (fam : Family P 647) : False := by
  have h647 := fam.supplier
  exact fam.square h647 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_653 {P : Finset ℕ} (fam : Family P 653) : False := by
  have h653 := fam.supplier
  have h109 : 109 ∈ P := fam.child h653 (by norm_num) (by decide) (by decide) (by decide)
  have h11 : 11 ∈ P := fam.child h109 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 11 ≠ 653) (fam.supplier_only 11 h11 (by decide))

private theorem case_659 {P : Finset ℕ} (fam : Family P 659) : False := by
  have h659 := fam.supplier
  have h11 : 11 ∈ P := fam.child h659 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 11 ≠ 659) (fam.supplier_only 11 h11 (by decide))

private theorem case_677 {P : Finset ℕ} (fam : Family P 677) : False := by
  have h677 := fam.supplier
  have h113 : 113 ∈ P := fam.child h677 (by norm_num) (by decide) (by decide) (by decide)
  exact (by decide : 113 ≠ 677) (fam.supplier_only 113 h113 (by decide))

private theorem case_683 {P : Finset ℕ} (fam : Family P 683) : False := by
  have h683 := fam.supplier
  exact fam.square h683 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_701 {P : Finset ℕ} (fam : Family P 701) : False := by
  have h701 := fam.supplier
  exact fam.square h701 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_719 {P : Finset ℕ} (fam : Family P 719) : False := by
  have h719 := fam.supplier
  exact fam.square h719 (c:=3) (by norm_num) (by decide) (by decide) (by decide)

private theorem case_743 {P : Finset ℕ} (fam : Family P 743) : Viable (fiveCfg [3,31,79,157,313,743]) (fiveRoot [3,31,79,157,313,743] [743] 2) := by
  have h743 := fam.supplier
  have h313 := fam.seed
  have h157 : 157 ∈ P := fam.child h313 (by norm_num) (by decide) (by decide) (by decide)
  have h79 : 79 ∈ P := fam.child h157 (by norm_num) (by decide) (by decide) (by decide)
  have h3 : 3 ∈ P := fam.child h743 (by decide) (by decide) (by decide) (by decide)
  have h31 : 31 ∈ P := fam.child h743 (by norm_num) (by decide) (by decide) (by decide)
  apply start fam (by decide)
  simp only [List.toFinset_cons, List.toFinset_nil, insert_subset_iff, empty_subset, and_true]
  exact ⟨h3,h31,h79,h157,h313,h743⟩

private def screenedSuppliers : List ℕ := [11,17,23,29,41,47,53,59,71,83,89,101,107,113,131,137,149,167,173,179,191,197,227,233,239,251,257,263,269,281,293,311,317,347,353,359,383,389,401,419,431,443,449,461,467,479,491,503,509,521,557,563,569,587,593,599,617,641,647,653,659,677,683,701,719,743]

private theorem screenedTable : ∀ i : Fin 126, let p := 6*i.val+5
    p = 5 ∨ p ∈ screenedSuppliers ∨
      ([5,7,11,13,17,19,23] : List ℕ).any (fun k => decide (1<k ∧ k<p ∧ p%k=0)) = true := by decide +kernel

private theorem suppliers (i : Fin 759) (hp : i.val.Prime) (h2 : i.val ≠ 2)
    (h5 : i.val ≠ 5) (h3 : 3 ∣ i.val+1) : i.val ∈ ([11,17,23,29,41,47,53,59,71,83,89,101,107,113,131,137,149,167,173,179,191,197,227,233,239,251,257,263,269,281,293,311,317,347,353,359,383,389,401,419,431,443,449,461,467,479,491,503,509,521,557,563,569,587,593,599,617,641,647,653,659,677,683,701,719,743] : List ℕ) := by
  have ho := hp.eq_two_or_odd
  have hodd : i.val%2 = 1 := by omega
  have he : 6*(i.val/6)+5 = i.val := by omega
  have hb : i.val/6 < 126 := by omega
  have ht := screenedTable ⟨i.val/6,hb⟩
  change 6*(i.val/6)+5 = 5 ∨ 6*(i.val/6)+5 ∈ screenedSuppliers ∨ _ at ht
  rw [he] at ht
  rcases ht with h | h | h
  · exact (h5 h).elim
  · exact h
  · obtain ⟨k,_,hk⟩ := List.any_eq_true.mp h
    simp only [decide_eq_true_eq] at hk
    obtain ⟨hl,hr,hd⟩ := hk
    have hfactor := hp.eq_one_or_self_of_dvd k (Nat.dvd_of_mod_eq_zero hd)
    omega

theorem nonSmooth_false {q : ℕ} {P : Finset ℕ} (fam : Family P q)
    (smooth : ∀ m : ℕ, m ≤ 599 → m+1 ∣ 9600 → q ≠ m)
    (hq : q.Prime) (h2 : q ≠ 2) (h5 : q ≠ 5) (h3 : 3 ∣ q+1) (h758 : q ≤ 758) : False := by
  have hs := suppliers ⟨q,by omega⟩ hq h2 h5 h3
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact smooth 11 (by decide) (by decide) rfl
  · exact case_17 fam
  · exact smooth 23 (by decide) (by decide) rfl
  · exact smooth 29 (by decide) (by decide) rfl
  · exact closed_41 (case_41 fam)
  · exact smooth 47 (by decide) (by decide) rfl
  · exact case_53 fam
  · exact smooth 59 (by decide) (by decide) rfl
  · exact case_71 fam
  · exact closed_83 (case_83 fam)
  · exact case_89 fam
  · exact case_101 fam
  · exact case_107 fam
  · exact closed_113 (case_113 fam)
  · exact case_131 fam
  · exact case_137 fam
  · exact smooth 149 (by decide) (by decide) rfl
  · exact closed_167 (case_167 fam)
  · exact case_173 fam
  · exact case_179 fam
  · exact smooth 191 (by decide) (by decide) rfl
  · exact case_197 fam
  · exact closed_227 (case_227 fam)
  · exact case_233 fam
  · exact smooth 239 (by decide) (by decide) rfl
  · exact case_251 fam
  · exact case_257 fam
  · exact case_263 fam
  · exact case_269 fam
  · exact case_281 fam
  · exact case_293 fam
  · exact closed_311 (case_311 fam)
  · exact case_317 fam
  · exact case_347 fam
  · exact case_353 fam
  · exact case_359 fam
  · exact smooth 383 (by decide) (by decide) rfl
  · exact closed_389 (case_389 fam)
  · exact case_401 fam
  · exact closed_419 (case_419 fam)
  · exact case_431 fam
  · exact closed_443 (case_443 fam)
  · exact case_449 fam
  · exact case_461 fam
  · exact case_467 fam
  · exact smooth 479 (by decide) (by decide) rfl
  · exact case_491 fam
  · exact case_503 fam
  · exact case_509 fam
  · exact case_521 fam
  · exact case_557 fam
  · exact case_563 fam
  · exact closed_569 (case_569 fam)
  · exact case_587 fam
  · exact case_593 fam
  · exact smooth 599 (by decide) (by decide) rfl
  · exact closed_617 (case_617 fam)
  · exact case_641 fam
  · exact case_647 fam
  · exact case_653 fam
  · exact case_659 fam
  · exact case_677 fam
  · exact case_683 fam
  · exact case_701 fam
  · exact case_719 fam
  · exact closed_743 (case_743 fam)

end FiveBridge

set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R2_H2_R1.H2 := by
  intro q hq h2 h5 h3 _ _ _ hex _
  refine ⟨0, ?_⟩
  intro n hn hs he hm ha hqn _ _ _ _ _ _ _
  exfalso
  obtain ⟨c,hc,hd,hnot⟩ := hex
  have non (m : ℕ) (_hm : m ≤ 599) (smooth : m+1 ∣ 9600) : q ≠ m := by
    rintro rfl
    have hfac : c ∣ 2^7*3*5^2 := hd.trans smooth
    rcases hc.dvd_mul.mp hfac with h | h
    · rcases hc.dvd_mul.mp h with h | h
      · have he := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)
        exact hnot (by simp [he])
      · have he := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp h
        exact hnot (by simp [he])
    · have he := (Nat.prime_dvd_prime_iff_eq hc (by decide : Nat.Prime 5)).mp (hc.dvd_of_dvd_pow h)
      exact hnot (by simp [he])
  obtain ⟨hP,no5,E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.setup hn hs
  rw [he] at E
  have hqP : q ∈ (n.primeFactors.erase 2).filter (fun r => r ∉ ({5}:Finset ℕ)) := by
    simpa only [Finset.mem_filter,Finset.mem_erase,Finset.mem_singleton] using
      And.intro (And.intro h2 (Nat.mem_primeFactors.mpr ⟨hq,hqn,hn.2.ne'⟩)) h5
  have f := FiveBridge.family hP no5 hqP h3 E ha hm
  have bound := FiveFourSupplier.supplier_le hP no5 E (by omega) hqP h3
  exact FiveBridge.nonSmooth_false f non hq h2 h5 h3 bound
