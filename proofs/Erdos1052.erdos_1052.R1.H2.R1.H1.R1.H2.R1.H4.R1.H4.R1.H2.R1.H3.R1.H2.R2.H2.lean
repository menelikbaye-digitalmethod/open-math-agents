import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R2

/-!
With 5 present, it is the only simple supplier of 3. This excludes 11 and
all suppliers having 11 as a factor of their shift. The excluded primes 13
and 19 give further restrictions. The table bounds the contribution that
can pass through each small prime in the parent's Graham weight inequality.
-/

open scoped Classical BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one B_anti one_add_le_B)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open private OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R2.core_257 OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R2.leaf_contradiction_257 from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R2

namespace OMA.E257Without13Or19

def weight (p : ℕ) : ℚ :=
  if p = 3 then 2048 / 1251 else
  if p = 5 then 512 / 417 else
  if p = 7 then 1024 / 891 else
  if p = 31 then 2560512 / 2434513 else
  if p = 61 then 2480496 / 2434513 else
  if p = 79 then 1280 / 1251 else
  if p = 127 then 640128 / 634873 else
  if p = 157 then 1264 / 1251 else
  if p = 223 then 896 / 891 else
  if p = 313 then 1256 / 1251 else
  if p = 487 then 2440488 / 2434513 else
  ((p : ℚ)+1)/((p : ℚ)-1)

lemma lower_257 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1)*(1+257^e)*∏ p ∈ P, (p+1) = 2^(m+1)*257^e*∏ p ∈ P, p)
    (ha : m%16=8) (h3 : 3 ∈ P) (h7 : 7 ∈ P) (h31 : 31 ∈ P) : 11 ≤ m := by
  by_contra! small
  have hm : m = 8 := by omega
  subst m
  have sub : ({3,7,31} : Finset ℕ) ⊆ P := Finset.insert_subset_iff.mpr
    ⟨h3, Finset.insert_subset_iff.mpr ⟨h7, Finset.singleton_subset_iff.mpr h31⟩⟩
  have d := Finset.prod_dvd_prod_of_subset _ _ (fun p => p+1) sub
  have ds : 2^10 ∣ ∏ p ∈ P, (p+1) := by
    have hval : (∏ p ∈ ({3,7,31} : Finset ℕ), (p+1)) = 2^10 := by decide
    rwa [hval] at d
  have dr := ds.trans (dvd_mul_left (∏ p ∈ P, (p+1)) ((2^8+1)*(1+257^e)))
  rw [E, Nat.mul_assoc] at dr
  have htwo : 2 ∣ 257^e * ∏ p ∈ P, p :=
    Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2^9) dr
  rcases Nat.prime_two.dvd_mul.mp htwo with h | h
  · exact (by decide : ¬ 2 ∣ 257) (Nat.prime_two.dvd_of_dvd_pow h)
  · obtain ⟨p,hp,hd⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp h
    exact (hP p hp).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hP p hp).1).mp hd).symm

lemma weight_bounds {p : ℕ} (hp : 2 ≤ p) :
    1 + 1/(p : ℚ) ≤ weight p ∧ weight p ≤ ((p : ℚ)+1)/((p : ℚ)-1) := by
  by_cases h3 : p = 3
  · subst p; norm_num [weight]
  by_cases h5 : p = 5
  · subst p; norm_num [weight]
  by_cases h7 : p = 7
  · subst p; norm_num [weight]
  by_cases h31 : p = 31
  · subst p; norm_num [weight]
  by_cases h61 : p = 61
  · subst p; norm_num [weight]
  by_cases h79 : p = 79
  · subst p; norm_num [weight]
  by_cases h127 : p = 127
  · subst p; norm_num [weight]
  by_cases h157 : p = 157
  · subst p; norm_num [weight]
  by_cases h223 : p = 223
  · subst p; norm_num [weight]
  by_cases h313 : p = 313
  · subst p; norm_num [weight]
  by_cases h487 : p = 487
  · subst p; norm_num [weight]
  simp only [weight, if_neg h3, if_neg h5, if_neg h7, if_neg h31, if_neg h61, if_neg h79, if_neg h127, if_neg h157, if_neg h223, if_neg h313, if_neg h487]
  exact ⟨one_add_le_B hp,le_rfl⟩

/-- The cofactor k=(p+1)/c keeps each finite certificate small. -/
lemma locate {p c M : ℕ} (exceptions : List ℕ) (hc : 0 < c) (hp : p.Prime)
    (hd : c ∣ p+1) (h13 : p ≠ 13) (h19 : p ≠ 19)
    (h11d : ¬11 ∣ p+1) (h13d : ¬13 ∣ p+1) (h19d : ¬19 ∣ p+1)
    (hsq : ¬c*c ∣ p+1)
    (hmin : ∀ b : Fin c, b.val.Prime → b.val ≠ 2 → b.val ≠ 257 → ¬b.val ∣ p+1)
    (cert : ∀ k : Fin (M/c+2), let v := c*k.val-1
      v.Prime → v ≠ 13 → v ≠ 19 → ¬11 ∣ v+1 → ¬13 ∣ v+1 → ¬19 ∣ v+1 →
      ¬c*c ∣ v+1 → (∀ b : Fin (min c (M/c+2)), b.val.Prime → b.val ≠ 2 → b.val ≠ 257 → ¬b.val ∣ v+1) →
      v ∈ exceptions ∨ M ≤ v) : p ∈ exceptions ∨ M ≤ p := by
  by_cases far : M ≤ p
  · exact Or.inr far
  obtain ⟨k,hk⟩ := hd
  have bound : k ≤ M/c := (Nat.le_div_iff_mul_le hc).mpr (by rw [Nat.mul_comm, ← hk]; omega)
  have hv : c*k-1 = p := by omega
  have ht := cert ⟨k,by omega⟩
  simp only [hv] at ht
  exact ht hp h13 h19 h11d h13d h19d hsq (fun b => hmin ⟨b.val,b.isLt.trans_le (min_le_left _ _)⟩)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma impossible {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1)*(1+257^e)*∏ p ∈ P, (p+1) = 2^(m+1)*257^e*∏ p ∈ P, p)
    (hm : 11 ≤ m) (he : 2 ≤ e) (h5 : 5 ∈ P) (h13 : 13 ∉ P) (h19 : 19 ∉ P) : False := by
  obtain ⟨closed, _, unique, _, _, nosq, _⟩ := facts hP OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R2.core_257 E
  have only5 (p) (hp : p ∈ P) (hd : 3 ∣ p+1) : p = 5 :=
    unique 3 (by decide) (by decide) (by decide) p hp 5 h5 hd (by decide)
  have h11 : 11 ∉ P := fun h => (by decide : (11 : ℕ) ≠ 5) (only5 11 h (by decide))
  apply OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R2.leaf_contradiction_257 hP E hm he weight
  · exact fun p hp => weight_bounds (hP p hp).1.two_le
  · intro p hp c hc hd hmin hspecial
    have pp := (hP p hp).1
    have hb := (weight_bounds pp.two_le).2
    have p13 : p ≠ 13 := fun eq => h13 (eq ▸ hp)
    have p19 : p ≠ 19 := fun eq => h19 (eq ▸ hp)
    have d11 : ¬11 ∣ p+1 := fun h => h11 (closed 11 (by decide) (by decide) (by decide) p hp h)
    have d13 : ¬13 ∣ p+1 := fun h => h13 (closed 13 (by decide) (by decide) (by decide) p hp h)
    have d19 : ¬19 ∣ p+1 := fun h => h19 (closed 19 (by decide) (by decide) (by decide) p hp h)
    have least (b : Fin c) (hprime : b.val.Prime) (htwo : b.val ≠ 2) (hcore : b.val ≠ 257)
        (hdiv : b.val ∣ p+1) : False :=
      (Nat.not_le_of_lt b.isLt) (hmin b.val hprime htwo (by simpa using hcore) hdiv)
    have c3 := (hP c hc).1
    by_cases hc3 : c = 3
    · subst c; obtain rfl := only5 p hp hd; norm_num [weight]
    by_cases hc5 : c = 5
    · subst c
      have alt := locate [79] (by decide : 0 < 5) pp hd p13 p19 d11 d13 d19
        (nosq 5 c3 (by decide) (by decide) p hp) least (M := 139) (by decide +kernel)
      simp only [List.mem_cons, List.not_mem_nil, or_false, false_or] at alt
      rcases alt with rfl | far
      · norm_num [weight]
      · exact (mul_le_mul_of_nonneg_left (hb.trans (B_anti (by decide : 2 ≤ 139) far))
          (by positivity : (0 : ℚ) ≤ 1 + 1 / (5 : ℚ))).trans (by norm_num [weight])
    by_cases hc7 : c = 7
    · subst c
      have alt := locate [223] (by decide : 0 < 7) pp hd p13 p19 d11 d13 d19
        (nosq 7 c3 (by decide) (by decide) p hp) least (M := 433) (by decide +kernel)
      simp only [List.mem_cons, List.not_mem_nil, or_false, false_or] at alt
      rcases alt with rfl | far
      · norm_num [weight]
      · exact (mul_le_mul_of_nonneg_left (hb.trans (B_anti (by decide : 2 ≤ 433) far))
          (by positivity : (0 : ℚ) ≤ 1 + 1 / (7 : ℚ))).trans (by norm_num [weight])
    by_cases hc31 : c = 31
    · subst c
      have alt := locate [61] (by decide : 0 < 31) pp hd p13 p19 d11 d13 d19
        (nosq 31 c3 (by decide) (by decide) p hp) least (M := 991) (by decide +kernel)
      simp only [List.mem_cons, List.not_mem_nil, or_false, false_or] at alt
      rcases alt with rfl | far
      · norm_num [weight]
      · exact (mul_le_mul_of_nonneg_left (hb.trans (B_anti (by decide : 2 ≤ 991) far))
          (by positivity : (0 : ℚ) ≤ 1 + 1 / (31 : ℚ))).trans (by norm_num [weight])
    by_cases hc61 : c = 61
    · subst c
      have alt := locate [487] (by decide : 0 < 61) pp hd p13 p19 d11 d13 d19
        (nosq 61 c3 (by decide) (by decide) p hp) least (M := 1951) (by decide +kernel)
      simp only [List.mem_cons, List.not_mem_nil, or_false, false_or] at alt
      rcases alt with rfl | far
      · norm_num [weight]
      · exact (mul_le_mul_of_nonneg_left (hb.trans (B_anti (by decide : 2 ≤ 1951) far))
          (by positivity : (0 : ℚ) ≤ 1 + 1 / (61 : ℚ))).trans (by norm_num [weight])
    by_cases hc79 : c = 79
    · subst c
      have alt := locate [157] (by decide : 0 < 79) pp hd p13 p19 d11 d13 d19
        (nosq 79 c3 (by decide) (by decide) p hp) least (M := 631) (by decide +kernel)
      simp only [List.mem_cons, List.not_mem_nil, or_false, false_or] at alt
      rcases alt with rfl | far
      · norm_num [weight]
      · exact (mul_le_mul_of_nonneg_left (hb.trans (B_anti (by decide : 2 ≤ 631) far))
          (by positivity : (0 : ℚ) ≤ 1 + 1 / (79 : ℚ))).trans (by norm_num [weight])
    by_cases hc127 : c = 127
    · subst c
      have alt := locate [] (by decide : 0 < 127) pp hd p13 p19 d11 d13 d19
        (nosq 127 c3 (by decide) (by decide) p hp) least (M := 5000) (by decide +kernel)
      simp only [List.mem_cons, List.not_mem_nil, or_false, false_or] at alt
      have far := alt
      exact (mul_le_mul_of_nonneg_left (hb.trans (B_anti (by decide : 2 ≤ 5000) far))
          (by positivity : (0 : ℚ) ≤ 1 + 1 / (127 : ℚ))).trans (by norm_num [weight])
    by_cases hc157 : c = 157
    · subst c
      have alt := locate [313] (by decide : 0 < 157) pp hd p13 p19 d11 d13 d19
        (nosq 157 c3 (by decide) (by decide) p hp) least (M := 5000) (by decide +kernel)
      simp only [List.mem_cons, List.not_mem_nil, or_false, false_or] at alt
      rcases alt with rfl | far
      · norm_num [weight]
      · exact (mul_le_mul_of_nonneg_left (hb.trans (B_anti (by decide : 2 ≤ 5000) far))
          (by positivity : (0 : ℚ) ≤ 1 + 1 / (157 : ℚ))).trans (by norm_num [weight])
    by_cases hc223 : c = 223
    · subst c
      have alt := locate [] (by decide : 0 < 223) pp hd p13 p19 d11 d13 d19
        (nosq 223 c3 (by decide) (by decide) p hp) least (M := 1783) (by decide +kernel)
      simp only [List.mem_cons, List.not_mem_nil, or_false, false_or] at alt
      have far := alt
      exact (mul_le_mul_of_nonneg_left (hb.trans (B_anti (by decide : 2 ≤ 1783) far))
          (by positivity : (0 : ℚ) ≤ 1 + 1 / (223 : ℚ))).trans (by norm_num [weight])
    by_cases hc313 : c = 313
    · subst c
      have alt := locate [] (by decide : 0 < 313) pp hd p13 p19 d11 d13 d19
        (nosq 313 c3 (by decide) (by decide) p hp) least (M := 2503) (by decide +kernel)
      simp only [List.mem_cons, List.not_mem_nil, or_false, false_or] at alt
      have far := alt
      exact (mul_le_mul_of_nonneg_left (hb.trans (B_anti (by decide : 2 ≤ 2503) far))
          (by positivity : (0 : ℚ) ≤ 1 + 1 / (313 : ℚ))).trans (by norm_num [weight])
    by_cases hc487 : c = 487
    · subst c
      have alt := locate [] (by decide : 0 < 487) pp hd p13 p19 d11 d13 d19
        (nosq 487 c3 (by decide) (by decide) p hp) least (M := 5000) (by decide +kernel)
      simp only [List.mem_cons, List.not_mem_nil, or_false, false_or] at alt
      have far := alt
      exact (mul_le_mul_of_nonneg_left (hb.trans (B_anti (by decide : 2 ≤ 5000) far))
          (by positivity : (0 : ℚ) ≤ 1 + 1 / (487 : ℚ))).trans (by norm_num [weight])
    exact (hspecial (by simp [weight, hc3, hc5, hc7, hc31, hc61, hc79, hc127, hc157, hc223, hc313, hc487])).elim
  · norm_num [weight]
  · norm_num [weight]

end OMA.E257Without13Or19

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R2.H2 := by
  refine ⟨0, ?_⟩
  intro n h hS _ hmod dvd3 dvd5 dvd7 ndvd13 ndvd19 dvd31
  have hn := h.2.ne'
  have hz : Nat.Prime 257 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated hn hS
  have hzpf : 257 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, hn⟩
  have he := (hz.pow_dvd_iff_le_factorization hn).mp ((hS 257).mpr rfl).2.2
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({257} : Finset ℕ))
  have dvd_of_mem {q : ℕ} (hq : q ∈ P) : q ∣ n :=
    Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_filter.mp hq).1).2
  have h5 : 5 ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide,
    Nat.mem_primeFactors.mpr ⟨by decide, dvd5, hn⟩⟩, by decide⟩
  have mem {q : ℕ} (pq : q.Prime) (htwo : q ≠ 2) (hz : q ≠ 257) (hd : q ∣ n) : q ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨htwo, Nat.mem_primeFactors.mpr ⟨pq,hd,hn⟩⟩,
      fun hmem => hz (Finset.mem_singleton.mp hmem)⟩
  have ha := OMA.E257Without13Or19.lower_257 hP E hmod
    (mem (by decide) (by decide) (by decide) dvd3)
    (mem (by decide) (by decide) (by decide) dvd7)
    (mem (by decide) (by decide) (by decide) dvd31)
  exact False.elim (OMA.E257Without13Or19.impossible hP E ha he h5
    (fun hp => ndvd13 (dvd_of_mem hp)) (fun hp => ndvd19 (dvd_of_mem hp)))
