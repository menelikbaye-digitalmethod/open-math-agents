import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R2_H2_R1_H2_R1

/-! The shared supplier of 613 and 967 is incompatible with unitary balance. -/

-- Graham (1989) supplies the path-product method. We use the imported master_gen, facts,
-- split_estimate and finite_fiber lemmas, z11_61_31 (desk notes 90767 and 94530),
-- and the shared-supplier split and lower bound in #56292.
namespace SharedDonor
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R2 (split_estimate)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R2_H2_R1 (finite_fiber)

private def special : List ℕ := [3,5,7,31,43,61,127,241,307,613,967,5323,5503,6277,6793,8191,12553,16381,32257,39877,58321,64513,117127,131071,234211,466567,468421]
private def value (p : ℕ) : ℚ :=
  if p = 3 then (8/5 : ℚ) else
  if p = 5 then (6/5 : ℚ) else
  if p = 7 then (10892288/9484335 : ℚ) else
  if p = 31 then (64/61 : ℚ) else
  if p = 43 then (822272/803391 : ℚ) else
  if p = 61 then (62/61 : ℚ) else
  if p = 127 then (10143744/10064027 : ℚ) else
  if p = 241 then (10307264/10264473 : ℚ) else
  if p = 307 then (1361536/1354905 : ℚ) else
  if p = 613 then (9499808/9484335 : ℚ) else
  if p = 967 then (9494144/9484335 : ℚ) else
  if p = 5323 then (10307264/10305261 : ℚ) else
  if p = 5503 then (1937408/1937055 : ℚ) else
  if p = 6277 then (803584/803391 : ℚ) else
  if p = 6793 then (597872/597783 : ℚ) else
  if p = 8191 then (360448/360381 : ℚ) else
  if p = 12553 then (803456/803391 : ℚ) else
  if p = 16381 then (360404/360381 : ℚ) else
  if p = 32257 then (10064496/10064027 : ℚ) else
  if p = 39877 then (3509264/3509175 : ℚ) else
  if p = 58321 then (10264672/10264473 : ℚ) else
  if p = 64513 then (10064184/10064027 : ℚ) else
  if p = 117127 then (10073008/10072921 : ℚ) else
  if p = 131071 then (2097152/2097135 : ℚ) else
  if p = 234211 then (10305328/10305261 : ℚ) else
  if p = 466567 then (10264496/10264473 : ℚ) else
  if p = 468421 then (10305284/10305261 : ℚ) else
  1
private def W (p : ℕ) : ℚ := if p ∈ special then value p else ((p:ℚ)+1)/((p:ℚ)-1)
private theorem bounds {p : ℕ} (hp : p.Prime) :
    1+1/(p:ℚ) ≤ W p ∧ W p ≤ ((p:ℚ)+1)/((p:ℚ)-1) := by
  by_cases h : p ∈ special
  · simp only [special, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  · simpa only [W,if_neg h] using And.intro (one_add_le_B hp.two_le) (le_refl (((p:ℚ)+1)/((p:ℚ)-1)))
private theorem lower {p : ℕ} (hp : p.Prime) : 1 ≤ W p := by
  exact (le_add_of_nonneg_right (by positivity : (0:ℚ) ≤ 1/(p:ℚ))).trans (bounds hp).1

-- Small multipliers either share a smaller eligible divisor, give a composite,
-- or give one of the explicit exceptions. The prime 3697 would use 43 twice.
private theorem gap {c p K lo : ℕ} (xs ds fs : List ℕ)
    (good : ∀ d ∈ ds, d.Prime ∧ d ≠ 2 ∧ d ≠ 11 ∧ d < c)
    (table : ((List.range K).all fun i =>
      let t := c*i-1
      decide (t < lo ∨ t = 3697 ∨ t ∈ xs ∨ (ds.any fun d => decide (d ∣ i)) = true ∨
        (fs.any fun d => decide (1 < d ∧ d < t ∧ d ∣ t)) = true)) = true)
    (hp : p.Prime) (lb : lo ≤ p) (hn : p ≠ 3697) (hd : c ∣ p+1)
    (hm : ∀ d : ℕ, d.Prime → d ≠ 2 → d ∉ ({11} : Finset ℕ) → d ∣ p+1 → c ≤ d) :
    p ∈ xs ∨ c*K-1 ≤ p := by
  obtain ⟨m,eq⟩ := hd
  have em : c*m-1=p := by omega
  by_cases h : m<K
  · have ht := of_decide_eq_true (List.all_eq_true.mp table m (List.mem_range.mpr h))
    rw [em] at ht
    rcases ht with h|h|h|h|h
    · omega
    · contradiction
    · exact Or.inl h
    · obtain ⟨d,hm',dv⟩ := List.any_eq_true.mp h
      obtain ⟨dp,d2,d11,lt⟩ := good d hm'
      have dd : d ∣ p+1 := eq ▸ (of_decide_eq_true dv).trans (dvd_mul_left m c)
      exact (not_le_of_gt lt (hm d dp d2 (by simpa using d11) dd)).elim
    · obtain ⟨d,_,cert⟩ := List.any_eq_true.mp h
      obtain ⟨h1,h2,h3⟩ := of_decide_eq_true cert
      exact (Nat.not_prime_of_dvd_of_ne h3 (by omega) (by omega) hp).elim
  · have hh := Nat.mul_le_mul_left c (Nat.le_of_not_gt h)
    exact Or.inr (em ▸ Nat.sub_le_sub_right hh 1)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem up43 {p : ℕ} (hp : p.Prime) (lb : 3181 ≤ p) (hn : p ≠ 3697)
    (hd : 43 ∣ p+1) (hm : ∀ d : ℕ, d.Prime → d ≠ 2 → d ∉ ({11} : Finset ℕ) → d ∣ p+1 → 43 ≤ d) :
    (1+1/(43:ℚ))*W p ≤ W 43 := by
  have g := gap (c:=43) (K:=194) (lo:=3181) [5503,6277,6793] [3,5,29,37] [2,3,5,7,11,13,17,19,23,31,41,53,59,71]
    (by decide +kernel) (by decide +kernel) hp lb hn hd hm
  rcases g with h|h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl <;> decide +kernel
  · have z := (bounds hp).2.trans (B_anti (a:=8341) (by decide) h)
    exact (mul_le_mul_of_nonneg_left z (by positivity : (0:ℚ) ≤ 1+1/(43:ℚ))).trans (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem up127 {p : ℕ} (hp : p.Prime) (lb : 2 ≤ p) (hn : p ≠ 3697)
    (hd : 127 ∣ p+1) (hm : ∀ d : ℕ, d.Prime → d ≠ 2 → d ∉ ({11} : Finset ℕ) → d ∣ p+1 → 127 ≤ d) :
    (1+1/(127:ℚ))*W p ≤ W 127 := by
  have g := gap (c:=127) (K:=338) (lo:=2) [32257,39877] [3,5,7,13,17,29,31,37,61,71,73,103] [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,59,61,67,71,73,97]
    (by decide +kernel) (by decide +kernel) hp lb hn hd hm
  rcases g with h|h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl <;> decide +kernel
  · have z := (bounds hp).2.trans (B_anti (a:=42925) (by decide) h)
    exact (mul_le_mul_of_nonneg_left z (by positivity : (0:ℚ) ≤ 1+1/(127:ℚ))).trans (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem up241 {p : ℕ} (hp : p.Prime) (lb : 2 ≤ p) (hn : p ≠ 3697)
    (hd : 241 ∣ p+1) (hm : ∀ d : ℕ, d.Prime → d ≠ 2 → d ∉ ({11} : Finset ℕ) → d ∣ p+1 → 241 ≤ d) :
    (1+1/(241:ℚ))*W p ≤ W 241 := by
  have g := gap (c:=241) (K:=430) (lo:=2) [58321] [3,5,7,13,17,19,23,43,47,61,71,199,211] [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,83,97,101,107,109,113,127,131,157,173,197,199,211]
    (by decide +kernel) (by decide +kernel) hp lb hn hd hm
  rcases g with h|h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    decide +kernel
  · have z := (bounds hp).2.trans (B_anti (a:=103629) (by decide) h)
    exact (mul_le_mul_of_nonneg_left z (by positivity : (0:ℚ) ≤ 1+1/(241:ℚ))).trans (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem up5323 {p : ℕ} (hp : p.Prime) (lb : 2 ≤ p) (hn : p ≠ 3697)
    (hd : 5323 ∣ p+1) (hm : ∀ d : ℕ, d.Prime → d ≠ 2 → d ∉ ({11} : Finset ℕ) → d ∣ p+1 → 5323 ≤ d) :
    (1+1/(5323:ℚ))*W p ≤ W 5323 := by
  have g := gap (c:=5323) (K:=58) (lo:=2) [234211] [3,7] [2,3,5,7,13,23,29,67,97,109]
    (by decide +kernel) (by decide +kernel) hp lb hn hd hm
  rcases g with h|h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    decide +kernel
  · have z := (bounds hp).2.trans (B_anti (a:=308733) (by decide) h)
    exact (mul_le_mul_of_nonneg_left z (by positivity : (0:ℚ) ≤ 1+1/(5323:ℚ))).trans (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem up5503 {p : ℕ} (hp : p.Prime) (lb : 2 ≤ p) (hn : p ≠ 3697)
    (hd : 5503 ∣ p+1) (hm : ∀ d : ℕ, d.Prime → d ≠ 2 → d ∉ ({11} : Finset ℕ) → d ∣ p+1 → 5503 ≤ d) :
    (1+1/(5503:ℚ))*W p ≤ W 5503 := by
  have g := gap (c:=5503) (K:=706) (lo:=2) [3874111] [3,5,7,13,17,23,29,37,43,101,127,137,157,199,223,313] [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,113,137,167,197,227,239,251,257,349,353,373,409,419,431,439,479,491,599,607,641,757,809,811,827,839,947,1063,1069,1181]
    (by decide +kernel) (by decide +kernel) hp lb hn hd hm
  rcases g with h|h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    decide +kernel
  · have z := (bounds hp).2.trans (B_anti (a:=3885117) (by decide) h)
    exact (mul_le_mul_of_nonneg_left z (by positivity : (0:ℚ) ≤ 1+1/(5503:ℚ))).trans (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem up6277 {p : ℕ} (hp : p.Prime) (lb : 2 ≤ p) (hn : p ≠ 3697)
    (hd : 6277 ∣ p+1) (hm : ∀ d : ℕ, d.Prime → d ≠ 2 → d ∉ ({11} : Finset ℕ) → d ∣ p+1 → 6277 ≤ d) :
    (1+1/(6277:ℚ))*W p ≤ W 6277 := by
  have g := gap (c:=6277) (K:=4) (lo:=2) [12553] [] [2]
    (by decide +kernel) (by decide +kernel) hp lb hn hd hm
  rcases g with h|h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    decide +kernel
  · have z := (bounds hp).2.trans (B_anti (a:=25107) (by decide) h)
    exact (mul_le_mul_of_nonneg_left z (by positivity : (0:ℚ) ≤ 1+1/(6277:ℚ))).trans (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem up6793 {p : ℕ} (hp : p.Prime) (lb : 2 ≤ p) (hn : p ≠ 3697)
    (hd : 6793 ∣ p+1) (hm : ∀ d : ℕ, d.Prime → d ≠ 2 → d ∉ ({11} : Finset ℕ) → d ∣ p+1 → 6793 ≤ d) :
    (1+1/(6793:ℚ))*W p ≤ W 6793 := by
  have g := gap (c:=6793) (K:=178) (lo:=2) [1195567] [3,5,7,73] [2,3,5,7,11,13,17,19,23,29,31,41,43,47,53,61,71,103,127,181,197,257,293,709]
    (by decide +kernel) (by decide +kernel) hp lb hn hd hm
  rcases g with h|h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    decide +kernel
  · have z := (bounds hp).2.trans (B_anti (a:=1209153) (by decide) h)
    exact (mul_le_mul_of_nonneg_left z (by positivity : (0:ℚ) ≤ 1+1/(6793:ℚ))).trans (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem up8191 {p : ℕ} (hp : p.Prime) (lb : 2 ≤ p) (hn : p ≠ 3697)
    (hd : 8191 ∣ p+1) (hm : ∀ d : ℕ, d.Prime → d ≠ 2 → d ∉ ({11} : Finset ℕ) → d ∣ p+1 → 8191 ≤ d) :
    (1+1/(8191:ℚ))*W p ≤ W 8191 := by
  have g := gap (c:=8191) (K:=4) (lo:=2) [16381] [] [2]
    (by decide +kernel) (by decide +kernel) hp lb hn hd hm
  rcases g with h|h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    decide +kernel
  · have z := (bounds hp).2.trans (B_anti (a:=32763) (by decide) h)
    exact (mul_le_mul_of_nonneg_left z (by positivity : (0:ℚ) ≤ 1+1/(8191:ℚ))).trans (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem up12553 {p : ℕ} (hp : p.Prime) (lb : 2 ≤ p) (hn : p ≠ 3697)
    (hd : 12553 ∣ p+1) (hm : ∀ d : ℕ, d.Prime → d ≠ 2 → d ∉ ({11} : Finset ℕ) → d ∣ p+1 → 12553 ≤ d) :
    (1+1/(12553:ℚ))*W p ≤ W 12553 := by
  have g := gap (c:=12553) (K:=130) (lo:=2) [1606783] [3,5,13,19] [2,3,5,7,11,13,17,19,23,29,31,37,43,53,59,73,83,97,151,173,233,251,457,661]
    (by decide +kernel) (by decide +kernel) hp lb hn hd hm
  rcases g with h|h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    decide +kernel
  · have z := (bounds hp).2.trans (B_anti (a:=1631889) (by decide) h)
    exact (mul_le_mul_of_nonneg_left z (by positivity : (0:ℚ) ≤ 1+1/(12553:ℚ))).trans (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem up16381 {p : ℕ} (hp : p.Prime) (lb : 2 ≤ p) (hn : p ≠ 3697)
    (hd : 16381 ∣ p+1) (hm : ∀ d : ℕ, d.Prime → d ≠ 2 → d ∉ ({11} : Finset ℕ) → d ∣ p+1 → 16381 ≤ d) :
    (1+1/(16381:ℚ))*W p ≤ W 16381 := by
  have g := gap (c:=16381) (K:=46) (lo:=2) [720763] [3,5,19] [2,3,5,7,13,17,19,89,181,397]
    (by decide +kernel) (by decide +kernel) hp lb hn hd hm
  rcases g with h|h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    decide +kernel
  · have z := (bounds hp).2.trans (B_anti (a:=753525) (by decide) h)
    exact (mul_le_mul_of_nonneg_left z (by positivity : (0:ℚ) ≤ 1+1/(16381:ℚ))).trans (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem up32257 {p : ℕ} (hp : p.Prime) (lb : 2 ≤ p) (hn : p ≠ 3697)
    (hd : 32257 ∣ p+1) (hm : ∀ d : ℕ, d.Prime → d ≠ 2 → d ∉ ({11} : Finset ℕ) → d ∣ p+1 → 32257 ≤ d) :
    (1+1/(32257:ℚ))*W p ≤ W 32257 := by
  have g := gap (c:=32257) (K:=4) (lo:=2) [64513] [] [2]
    (by decide +kernel) (by decide +kernel) hp lb hn hd hm
  rcases g with h|h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    decide +kernel
  · have z := (bounds hp).2.trans (B_anti (a:=129027) (by decide) h)
    exact (mul_le_mul_of_nonneg_left z (by positivity : (0:ℚ) ≤ 1+1/(32257:ℚ))).trans (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem up39877 {p : ℕ} (hp : p.Prime) (lb : 2 ≤ p) (hn : p ≠ 3697)
    (hd : 39877 ∣ p+1) (hm : ∀ d : ℕ, d.Prime → d ≠ 2 → d ∉ ({11} : Finset ℕ) → d ∣ p+1 → 39877 ≤ d) :
    (1+1/(39877:ℚ))*W p ≤ W 39877 := by
  have g := gap (c:=39877) (K:=178) (lo:=2) [7018351] [3,5,31,37,67] [2,3,5,7,11,13,17,19,23,31,37,47,59,61,67,83,127,137,139,157,173,181,421,683,1493,1559]
    (by decide +kernel) (by decide +kernel) hp lb hn hd hm
  rcases g with h|h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    decide +kernel
  · have z := (bounds hp).2.trans (B_anti (a:=7098105) (by decide) h)
    exact (mul_le_mul_of_nonneg_left z (by positivity : (0:ℚ) ≤ 1+1/(39877:ℚ))).trans (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem up58321 {p : ℕ} (hp : p.Prime) (lb : 2 ≤ p) (hn : p ≠ 3697)
    (hd : 58321 ∣ p+1) (hm : ∀ d : ℕ, d.Prime → d ≠ 2 → d ∉ ({11} : Finset ℕ) → d ∣ p+1 → 58321 ≤ d) :
    (1+1/(58321:ℚ))*W p ≤ W 58321 := by
  have g := gap (c:=58321) (K:=16) (lo:=2) [466567] [] [2,3,5,7,17,73]
    (by decide +kernel) (by decide +kernel) hp lb hn hd hm
  rcases g with h|h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    decide +kernel
  · have z := (bounds hp).2.trans (B_anti (a:=933135) (by decide) h)
    exact (mul_le_mul_of_nonneg_left z (by positivity : (0:ℚ) ≤ 1+1/(58321:ℚ))).trans (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem up64513 {p : ℕ} (hp : p.Prime) (lb : 2 ≤ p) (hn : p ≠ 3697)
    (hd : 64513 ∣ p+1) (hm : ∀ d : ℕ, d.Prime → d ≠ 2 → d ∉ ({11} : Finset ℕ) → d ∣ p+1 → 64513 ≤ d) :
    (1+1/(64513:ℚ))*W p ≤ W 64513 := by
  have g := gap (c:=64513) (K:=312) (lo:=2) [] [3,5,7,13,17,37,47,71,97,103] [2,3,5,7,11,13,17,19,23,29,31,37,43,47,53,71,83,101,103,109,139,157,191,223,239,257,419,433,547,761,829,1231,1289,1399,2861,3191]
    (by decide +kernel) (by decide +kernel) hp lb hn hd hm
  rcases g with h|h
  · simp at h
  · have z := (bounds hp).2.trans (B_anti (a:=20128055) (by decide) h)
    exact (mul_le_mul_of_nonneg_left z (by positivity : (0:ℚ) ≤ 1+1/(64513:ℚ))).trans (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem up117127 {p : ℕ} (hp : p.Prime) (lb : 2 ≤ p) (hn : p ≠ 3697)
    (hd : 117127 ∣ p+1) (hm : ∀ d : ℕ, d.Prime → d ≠ 2 → d ∉ ({11} : Finset ℕ) → d ∣ p+1 → 117127 ≤ d) :
    (1+1/(117127:ℚ))*W p ≤ W 117127 := by
  have g := gap (c:=117127) (K:=172) (lo:=2) [] [3,5,13,23,29] [2,3,5,7,11,13,17,19,23,29,31,41,43,79,83,109,151,163,257,347,433,461,577,619,631,1097,2111,2609]
    (by decide +kernel) (by decide +kernel) hp lb hn hd hm
  rcases g with h|h
  · simp at h
  · have z := (bounds hp).2.trans (B_anti (a:=20145843) (by decide) h)
    exact (mul_le_mul_of_nonneg_left z (by positivity : (0:ℚ) ≤ 1+1/(117127:ℚ))).trans (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem up131071 {p : ℕ} (hp : p.Prime) (lb : 2 ≤ p) (hn : p ≠ 3697)
    (hd : 131071 ∣ p+1) (hm : ∀ d : ℕ, d.Prime → d ≠ 2 → d ∉ ({11} : Finset ℕ) → d ∣ p+1 → 131071 ≤ d) :
    (1+1/(131071:ℚ))*W p ≤ W 131071 := by
  have g := gap (c:=131071) (K:=34) (lo:=2) [4194271] [3,7] [2,3,5,7,11,13,17,311]
    (by decide +kernel) (by decide +kernel) hp lb hn hd hm
  rcases g with h|h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    decide +kernel
  · have z := (bounds hp).2.trans (B_anti (a:=4456413) (by decide) h)
    exact (mul_le_mul_of_nonneg_left z (by positivity : (0:ℚ) ≤ 1+1/(131071:ℚ))).trans (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem up234211 {p : ℕ} (hp : p.Prime) (lb : 2 ≤ p) (hn : p ≠ 3697)
    (hd : 234211 ∣ p+1) (hm : ∀ d : ℕ, d.Prime → d ≠ 2 → d ∉ ({11} : Finset ℕ) → d ∣ p+1 → 234211 ≤ d) :
    (1+1/(234211:ℚ))*W p ≤ W 234211 := by
  have g := gap (c:=234211) (K:=4) (lo:=2) [468421] [] [2]
    (by decide +kernel) (by decide +kernel) hp lb hn hd hm
  rcases g with h|h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl
    decide +kernel
  · have z := (bounds hp).2.trans (B_anti (a:=936843) (by decide) h)
    exact (mul_le_mul_of_nonneg_left z (by positivity : (0:ℚ) ≤ 1+1/(234211:ℚ))).trans (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem up466567 {p : ℕ} (hp : p.Prime) (lb : 2 ≤ p) (hn : p ≠ 3697)
    (hd : 466567 ∣ p+1) (hm : ∀ d : ℕ, d.Prime → d ≠ 2 → d ∉ ({11} : Finset ℕ) → d ∣ p+1 → 466567 ≤ d) :
    (1+1/(466567:ℚ))*W p ≤ W 466567 := by
  have g := gap (c:=466567) (K:=44) (lo:=2) [] [3] [2,3,5,7,11,13,19,23,31,53,61,277]
    (by decide +kernel) (by decide +kernel) hp lb hn hd hm
  rcases g with h|h
  · simp at h
  · have z := (bounds hp).2.trans (B_anti (a:=20528947) (by decide) h)
    exact (mul_le_mul_of_nonneg_left z (by positivity : (0:ℚ) ≤ 1+1/(466567:ℚ))).trans (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem up468421 {p : ℕ} (hp : p.Prime) (lb : 2 ≤ p) (hn : p ≠ 3697)
    (hd : 468421 ∣ p+1) (hm : ∀ d : ℕ, d.Prime → d ≠ 2 → d ∉ ({11} : Finset ℕ) → d ∣ p+1 → 468421 ≤ d) :
    (1+1/(468421:ℚ))*W p ≤ W 468421 := by
  have g := gap (c:=468421) (K:=44) (lo:=2) [] [3] [2,3,5,7,13,29,43,67,463,487]
    (by decide +kernel) (by decide +kernel) hp lb hn hd hm
  rcases g with h|h
  · simp at h
  · have z := (bounds hp).2.trans (B_anti (a:=20610523) (by decide) h)
    exact (mul_le_mul_of_nonneg_left z (by positivity : (0:ℚ) ≤ 1+1/(468421:ℚ))).trans (by decide +kernel)

private theorem shortBand (j K : ℕ) (E : Finset ℕ) (ds : List ℕ)
    (tab : ((List.range K).all fun k => let t := 2^k*11^j-1
      decide (k=0 ∨ t=1 ∨ t ∈ E ∨ (ds.any fun d => decide (1 < d ∧ d < t ∧ d ∣ t)) = true)) = true)
    (k : Fin K) (hk : 1 ≤ k.val) (hp : (2^k.val*11^j-1).Prime) : 2^k.val*11^j-1 ∈ E := by
  have hh := of_decide_eq_true (List.all_eq_true.mp tab k.val (List.mem_range.mpr k.isLt))
  rcases hh with hh|hh|hh|hh
  · omega
  · exact (Nat.not_prime_one (hh ▸ hp)).elim
  · exact hh
  · obtain ⟨d,_,cert⟩ := List.any_eq_true.mp hh
    obtain ⟨h1,h2,h3⟩ := of_decide_eq_true cert
    exact (Nat.not_prime_of_dvd_of_ne h3 (by omega) (by omega) hp).elim

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem band6 (T : Finset ℕ) (hp : ∀ q ∈ T, q.Prime)
    (hf : ∀ q ∈ T, ∃ k, 1 ≤ k ∧ q+1=2^k*11^6) :
    ∏ q ∈ T, W q ≤ (2500000353/2500000000 : ℚ) := by
  apply (finite_fiber W (fun q hq => ⟨lower hq,(bounds hq).2⟩) 6 4 ∅
    (by decide) (by decide) (by simp) (shortBand 6 4 ∅ [3,7,457] (by decide +kernel)) hp hf).trans
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem band5 (T : Finset ℕ) (hp : ∀ q ∈ T, q.Prime)
    (hf : ∀ q ∈ T, ∃ k, 1 ≤ k ∧ q+1=2^k*11^5) :
    ∏ q ∈ T, W q ≤ (10000003881/10000000000 : ℚ) := by
  apply (finite_fiber W (fun q hq => ⟨lower hq,(bounds hq).2⟩) 5 7 {10307263}
    (by decide) (by decide) (by intro q h; simp only [Finset.mem_singleton] at h; subst q; norm_num) (shortBand 5 7 {10307263} [3,5,7] (by decide +kernel)) hp hf).trans
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem band4 (T : Finset ℕ) (hp : ∀ q ∈ T, q.Prime)
    (hf : ∀ q ∈ T, ∃ k, 1 ≤ k ∧ q+1=2^k*11^4) :
    ∏ q ∈ T, W q ≤ (10000091707/10000000000 : ℚ) := by
  apply (finite_fiber W (fun q hq => ⟨lower hq,(bounds hq).2⟩) 4 10 {117127,7496191}
    (by decide) (by decide) (by intro q h; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl|rfl <;> norm_num) (shortBand 4 10 {117127,7496191} [3,7,257] (by decide +kernel)) hp hf).trans
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem band3 (T : Finset ℕ) (hp : ∀ q ∈ T, q.Prime)
    (hf : ∀ q ∈ T, ∃ k, 1 ≤ k ∧ q+1=2^k*11^3) :
    ∏ q ∈ T, W q ≤ (10001945503/10000000000 : ℚ) := by
  apply (finite_fiber W (fun q hq => ⟨lower hq,(bounds hq).2⟩) 3 14 {5323}
    (by decide) (by decide) (by intro q h; simp only [Finset.mem_singleton] at h; subst q; norm_num) (shortBand 3 14 {5323} [3,5,7,83] (by decide +kernel)) hp hf).trans
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem band2 (T : Finset ℕ) (hp : ∀ q ∈ T, q.Prime)
    (hf : ∀ q ∈ T, ∃ k, 1 ≤ k ∧ q+1=2^k*11^2) :
    ∏ q ∈ T, W q ≤ (10052076421/10000000000 : ℚ) := by
  apply (finite_fiber W (fun q hq => ⟨lower hq,(bounds hq).2⟩) 2 17 {241,967}
    (by decide) (by decide) (by intro q h; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl|rfl <;> norm_num) (shortBand 2 17 {241,967} [3,7,17,23,41] (by decide +kernel)) hp hf).trans
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem band1 (T : Finset ℕ) (hp : ∀ q ∈ T, q.Prime)
    (hf : ∀ q ∈ T, ∃ k, 1 ≤ k ∧ q+1=2^k*11^1) :
    ∏ q ∈ T, W q ≤ (5117509937/5000000000 : ℚ) := by
  apply (finite_fiber W (fun q hq => ⟨lower hq,(bounds hq).2⟩) 1 20 {43}
    (by decide) (by decide) (by intro q h; simp only [Finset.mem_singleton] at h; subst q; norm_num) (shortBand 1 20 {43} [3,5,7,19,229,743] (by decide +kernel)) hp hf).trans
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem band0 (T : Finset ℕ) (hp : ∀ q ∈ T, q.Prime)
    (hf : ∀ q ∈ T, ∃ k, 1 ≤ k ∧ q+1=2^k*11^0) :
    ∏ q ∈ T, W q ≤ (19435461339/10000000000 : ℚ) := by
  apply (finite_fiber W (fun q hq => ⟨lower hq,(bounds hq).2⟩) 0 24 {3,7,31,127,8191,131071,524287}
    (by decide) (by decide) (by intro q h; simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num) (shortBand 0 24 {3,7,31,127,8191,131071,524287} [3,7,23,47] (by decide +kernel)) hp hf).trans
  decide +kernel

private theorem leaves (L : Finset ℕ) (hp : ∀ q ∈ L, q.Prime ∧ q ≠ 2)
    (hL : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c ∈ ({11} : Finset ℕ)) :
    ∏ q ∈ L, W q ≤ (19999912217/10000000000 : ℚ) := by
  classical
  have hkj (q) (hq : q ∈ L) : ∃ k j : ℕ, 1 ≤ k ∧ q+1=2^k*11^j := by
    by_cases dy : ∃ k, q+1=2^k
    · obtain ⟨k,h⟩ := dy
      refine ⟨k,0,?_,by simpa using h⟩
      by_contra! bad
      have : k = 0 := by omega
      rw [this,pow_zero] at h
      have := (hp q hq).1.two_le
      omega
    · obtain ⟨k,j,hk,_,h⟩ := zleaf_form (by decide : Nat.Prime 11) (by decide) (hp q hq).1 (hp q hq).2 (hL q hq) dy
      exact ⟨k,j,hk,h⟩
  choose! k j hk he using hkj
  have tail7 (T : Finset ℕ) (hT : T ⊆ L) (hj : ∀ q ∈ T, 7 ≤ j q) :
      ∏ q ∈ T, W q ≤ (19487171/19487168 : ℚ) := by
    refine (Finset.prod_le_prod (fun q hq => (zero_le_one.trans (lower (hp q (hT hq)).1)))
      (fun q hq => (bounds (hp q (hT hq)).1).2)).trans ?_
    exact (zleaf_bound (z:=11) (by decide) 7 (by decide) T
      (fun q hq => ⟨k q,j q,hk q (hT hq),hj q hq,he q (hT hq)⟩)).trans (by decide +kernel)
  have tail6 (T : Finset ℕ) (hT : T ⊆ L) (hj : ∀ q ∈ T, 6 ≤ j q) :
      ∏ q ∈ T, W q ≤ (1250000369/1250000000 : ℚ) := by
    refine (split_estimate (L:=T) (β:=W) (a:=(2500000353/2500000000 : ℚ)) (b:=(19487171/19487168 : ℚ)) (fun q => j q=6) (by positivity) (fun q hq => zero_le_one.trans (lower (hp q (hT hq)).1)) ?_ ?_).trans (by decide +kernel)
    · intro U hU h
      exact band6 U (fun q hq => (hp q (hT (hU hq))).1)
        (fun q hq => ⟨k q,hk q (hT (hU hq)),by simpa only [h q hq] using he q (hT (hU hq))⟩)
    · intro U hU h
      exact tail7 U (hU.trans hT) (fun q hq => by have := hj q (hU hq); have := h q hq; omega)
  have tail5 (T : Finset ℕ) (hT : T ⊆ L) (hj : ∀ q ∈ T, 5 ≤ j q) :
      ∏ q ∈ T, W q ≤ (5000003417/5000000000 : ℚ) := by
    refine (split_estimate (L:=T) (β:=W) (a:=(10000003881/10000000000 : ℚ)) (b:=(1250000369/1250000000 : ℚ)) (fun q => j q=5) (by positivity) (fun q hq => zero_le_one.trans (lower (hp q (hT hq)).1)) ?_ ?_).trans (by decide +kernel)
    · intro U hU h
      exact band5 U (fun q hq => (hp q (hT (hU hq))).1)
        (fun q hq => ⟨k q,hk q (hT (hU hq)),by simpa only [h q hq] using he q (hT (hU hq))⟩)
    · intro U hU h
      exact tail6 U (hU.trans hT) (fun q hq => by have := hj q (hU hq); have := h q hq; omega)
  have tail4 (T : Finset ℕ) (hT : T ⊆ L) (hj : ∀ q ∈ T, 4 ≤ j q) :
      ∏ q ∈ T, W q ≤ (5000049271/5000000000 : ℚ) := by
    refine (split_estimate (L:=T) (β:=W) (a:=(10000091707/10000000000 : ℚ)) (b:=(5000003417/5000000000 : ℚ)) (fun q => j q=4) (by positivity) (fun q hq => zero_le_one.trans (lower (hp q (hT hq)).1)) ?_ ?_).trans (by decide +kernel)
    · intro U hU h
      exact band4 U (fun q hq => (hp q (hT (hU hq))).1)
        (fun q hq => ⟨k q,hk q (hT (hU hq)),by simpa only [h q hq] using he q (hT (hU hq))⟩)
    · intro U hU h
      exact tail5 U (hU.trans hT) (fun q hq => by have := hj q (hU hq); have := h q hq; omega)
  have tail3 (T : Finset ℕ) (hT : T ⊆ L) (hj : ∀ q ∈ T, 3 ≤ j q) :
      ∏ q ∈ T, W q ≤ (2000408813/2000000000 : ℚ) := by
    refine (split_estimate (L:=T) (β:=W) (a:=(10001945503/10000000000 : ℚ)) (b:=(5000049271/5000000000 : ℚ)) (fun q => j q=3) (by positivity) (fun q hq => zero_le_one.trans (lower (hp q (hT hq)).1)) ?_ ?_).trans (by decide +kernel)
    · intro U hU h
      exact band3 U (fun q hq => (hp q (hT (hU hq))).1)
        (fun q hq => ⟨k q,hk q (hT (hU hq)),by simpa only [h q hq] using he q (hT (hU hq))⟩)
    · intro U hU h
      exact tail4 U (hU.trans hT) (fun q hq => by have := hj q (hU hq); have := h q hq; omega)
  have tail2 (T : Finset ℕ) (hT : T ⊆ L) (hj : ∀ q ∈ T, 2 ≤ j q) :
      ∏ q ∈ T, W q ≤ (10054131131/10000000000 : ℚ) := by
    refine (split_estimate (L:=T) (β:=W) (a:=(10052076421/10000000000 : ℚ)) (b:=(2000408813/2000000000 : ℚ)) (fun q => j q=2) (by positivity) (fun q hq => zero_le_one.trans (lower (hp q (hT hq)).1)) ?_ ?_).trans (by decide +kernel)
    · intro U hU h
      exact band2 U (fun q hq => (hp q (hT (hU hq))).1)
        (fun q hq => ⟨k q,hk q (hT (hU hq)),by simpa only [h q hq] using he q (hT (hU hq))⟩)
    · intro U hU h
      exact tail3 U (hU.trans hT) (fun q hq => by have := hj q (hU hq); have := h q hq; omega)
  have tail1 (T : Finset ℕ) (hT : T ⊆ L) (hj : ∀ q ∈ T, 1 ≤ j q) :
      ∏ q ∈ T, W q ≤ (2058084639/2000000000 : ℚ) := by
    refine (split_estimate (L:=T) (β:=W) (a:=(5117509937/5000000000 : ℚ)) (b:=(10054131131/10000000000 : ℚ)) (fun q => j q=1) (by positivity) (fun q hq => zero_le_one.trans (lower (hp q (hT hq)).1)) ?_ ?_).trans (by decide +kernel)
    · intro U hU h
      exact band1 U (fun q hq => (hp q (hT (hU hq))).1)
        (fun q hq => ⟨k q,hk q (hT (hU hq)),by simpa only [h q hq] using he q (hT (hU hq))⟩)
    · intro U hU h
      exact tail2 U (hU.trans hT) (fun q hq => by have := hj q (hU hq); have := h q hq; omega)
  have tail0 (T : Finset ℕ) (hT : T ⊆ L) (hj : ∀ q ∈ T, 0 ≤ j q) :
      ∏ q ∈ T, W q ≤ (19999912217/10000000000 : ℚ) := by
    refine (split_estimate (L:=T) (β:=W) (a:=(19435461339/10000000000 : ℚ)) (b:=(2058084639/2000000000 : ℚ)) (fun q => j q=0) (by positivity) (fun q hq => zero_le_one.trans (lower (hp q (hT hq)).1)) ?_ ?_).trans (by decide +kernel)
    · intro U hU h
      exact band0 U (fun q hq => (hp q (hT (hU hq))).1)
        (fun q hq => ⟨k q,hk q (hT (hU hq)),by simpa only [h q hq] using he q (hT (hU hq))⟩)
    · intro U hU h
      exact tail1 U (hU.trans hT) (fun q hq => by have := hj q (hU hq); have := h q hq; omega)
  exact tail0 L (fun _ h => h) (fun _ _ => Nat.zero_le _)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R2_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1

set_option maxHeartbeats 3000000 in
private theorem impossible {m e t v : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hm : 20 ≤ m) (he6 : 6 ≤ e) (he : e%4=2) (hm2 : m%4=2)
    (E : (2^m+1)*(1+11^e)*(∏ p ∈ P, (p+1)) = 2^(m+1)*11^e*∏ p ∈ P,p)
    (h307 : 307∈P) (h613 : 613∈P) (ht : t∈P) (tlo : 3181 ≤ t) (dt : 43 ∣ t+1)
    (hv : v∈P) (vlo : 18968671 ≤ v) (dv : 592771 ∣ v+1) : False := by
  have hK := prime_dvd_prime_pow (e:=e) (z:=11) (by decide)
  obtain ⟨_,s2,s3,s4,_,s6,_,s8⟩ := facts hP hK E
  obtain ⟨d61,m61,_⟩ := z11_61_31 hP he E
  have d5 := five_dvd_two_pow_add_one hm2
  have m5 := s2 5 (by decide) (by decide) (by decide) d5
  have transW (p : ℕ) (hp : p ∈ P) (c : ℕ) (hc : c ∈ P) (hd : c ∣ p+1)
      (hmin : ∀ d : ℕ, d.Prime → d ≠ 2 → d ∉ ({11} : Finset ℕ) → d ∣ p+1 → c ≤ d)
      (hneq : W c ≠ ((c:ℚ)+1)/((c:ℚ)-1)) : (1+1/(c:ℚ))*W p ≤ W c := by
    have hnot : p ≠ 3697 := by rintro rfl; exact s6 43 (by decide) (by decide) (by decide) 3697 hp (by decide)
    have hsp : c ∈ special := by by_contra h; exact hneq (by simp [W,h])
    simp only [special,List.mem_cons,List.not_mem_nil,or_false] at hsp
    rcases hsp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [s3 3 (by norm_num) (by decide) (by decide) p hp 5 m5 hd (by decide)]
      decide +kernel
    · exact False.elim (s4 5 (by decide) (by decide) (by decide) d5 p hp hd)
    · rw [s3 7 (by norm_num) (by decide) (by decide) p hp 307 h307 hd (by decide)]
      decide +kernel
    · rw [s3 31 (by norm_num) (by decide) (by decide) p hp 61 m61 hd (by decide)]
      decide +kernel
    · exact up43 (hP p hp).1 ((s3 43 (by decide) (by decide) (by decide) p hp t ht hd dt).symm ▸ tlo) hnot hd hmin
    · exact False.elim (s8 61 (by decide) (by decide) (by decide) d61 p hp hd)
    · exact up127 (hP p hp).1 (hP p hp).1.two_le hnot hd hmin
    · exact up241 (hP p hp).1 (hP p hp).1.two_le hnot hd hmin
    · rw [s3 307 (by norm_num) (by decide) (by decide) p hp 613 h613 hd (by decide)]
      decide +kernel
    · rw [s3 613 (by norm_num) (by decide) (by decide) p hp v hv hd ((by decide : 613 ∣ 592771).trans dv)]
      have hb := (bounds (hP v hv).1).2.trans (B_anti (a:=18968671) (by decide) vlo)
      exact (mul_le_mul_of_nonneg_left hb (by positivity : (0:ℚ) ≤ 1+1/(613:ℚ))).trans (by decide +kernel)
    · rw [s3 967 (by norm_num) (by decide) (by decide) p hp v hv hd ((by decide : 967 ∣ 592771).trans dv)]
      have hb := (bounds (hP v hv).1).2.trans (B_anti (a:=18968671) (by decide) vlo)
      exact (mul_le_mul_of_nonneg_left hb (by positivity : (0:ℚ) ≤ 1+1/(967:ℚ))).trans (by decide +kernel)
    · exact up5323 (hP p hp).1 (hP p hp).1.two_le hnot hd hmin
    · exact up5503 (hP p hp).1 (hP p hp).1.two_le hnot hd hmin
    · exact up6277 (hP p hp).1 (hP p hp).1.two_le hnot hd hmin
    · exact up6793 (hP p hp).1 (hP p hp).1.two_le hnot hd hmin
    · exact up8191 (hP p hp).1 (hP p hp).1.two_le hnot hd hmin
    · exact up12553 (hP p hp).1 (hP p hp).1.two_le hnot hd hmin
    · exact up16381 (hP p hp).1 (hP p hp).1.two_le hnot hd hmin
    · exact up32257 (hP p hp).1 (hP p hp).1.two_le hnot hd hmin
    · exact up39877 (hP p hp).1 (hP p hp).1.two_le hnot hd hmin
    · exact up58321 (hP p hp).1 (hP p hp).1.two_le hnot hd hmin
    · exact up64513 (hP p hp).1 (hP p hp).1.two_le hnot hd hmin
    · exact up117127 (hP p hp).1 (hP p hp).1.two_le hnot hd hmin
    · exact up131071 (hP p hp).1 (hP p hp).1.two_le hnot hd hmin
    · exact up234211 (hP p hp).1 (hP p hp).1.two_le hnot hd hmin
    · exact up466567 (hP p hp).1 (hP p hp).1.two_le hnot hd hmin
    · exact up468421 (hP p hp).1 (hP p hp).1.two_le hnot hd hmin
  obtain ⟨L,hLP,hL,htot⟩ := master_gen hP hK (pow_pos (by decide : 0<11) e) E W
    (fun p hp => bounds (hP p hp).1) transW
  have h2m : 1+1/(2:ℚ)^m ≤ 1+1/(2:ℚ)^20 := by
    have h := one_div_le_one_div_of_le (by positivity : (0:ℚ)<2^20) (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) hm)
    linarith
  have h11e : (((1+11^e : ℕ):ℚ)/(11^e : ℕ)) ≤ 1+1/(11:ℚ)^6 := by
    push_cast
    rw [add_div,div_self (by positivity : (11:ℚ)^e ≠ 0)]
    have h := one_div_le_one_div_of_le (by positivity : (0:ℚ)<11^6) (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤11) he6)
    linarith
  have lcap := leaves L (fun q hq => hP q (hLP hq)) hL
  have upper := mul_le_mul (mul_le_mul h2m h11e (by positivity) (by positivity)) lcap
    (Finset.prod_nonneg fun q hq => zero_le_one.trans (lower (hP q (hLP hq)).1)) (by positivity)
  exact (not_le_of_gt (by decide +kernel :
    (1+1/(2:ℚ)^20)*(1+1/(11:ℚ)^6)*(19999912217/10000000000 : ℚ) < 2)) (htot.trans upper)
end SharedDonor
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R2_H2_R1_H2_R1.H1 := by
  refine ⟨0,?_⟩
  intro n hn hu e22 he e3 e5 e7 hbig hm h20 h28 hn7 hn13 hn43 h307 h127 h241 ht hx hy shared
  have he6 : 6≤n.factorization 11 := le_trans (by decide : 6≤22) e22
  have hn0 := hn.2.ne'
  have h11pf : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by norm_num, Nat.dvd_of_factorization_pos (ne_of_gt (lt_of_lt_of_le (by decide : 0<22) e22)), hn0⟩
  have hs {p : ℕ} (hp : p ∈ n.primeFactors) (hp2 : p ≠ 2) (hp11 : p ≠ 11) :
      n.factorization p = 1 := by
    have hpr := (Nat.mem_primeFactors.mp hp).1
    have hpos := hpr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    by_contra hne
    exact hp11 ((hu p).mp ⟨hpr,hp2,(hpr.pow_dvd_iff_le_factorization hn0).mpr (by clear * - hpos hne; omega)⟩)
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  obtain ⟨hP,E⟩ := kernel_balance_one hn h11pf (by decide) (fun p hp h2 h11 => hs hp h2 h11)
  change ∀ p ∈ P, p.Prime ∧ p ≠ 2 at hP
  change (2^n.factorization 2+1)*(1+11^n.factorization 11)*(∏ p ∈ P, (p+1)) =
    2^(n.factorization 2+1)*11^n.factorization 11*(∏ p ∈ P, p) at E
  rw [Nat.factorization_def n Nat.prime_two] at E
  have mem {q : ℕ} (hq : q ∈ n.primeFactors) (h : 11<q) : q ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ne_of_gt (lt_trans (by decide : 2<11) h),hq⟩,by simpa only [Finset.mem_singleton] using (ne_of_gt h)⟩
  obtain ⟨t,htp,_,tlo,dt,_⟩ := ht
  have m307 : 307∈P := mem (Nat.mem_primeFactors.mpr ⟨by norm_num,h307,hn0⟩) (by decide)
  have mt : t∈P := mem htp (lt_of_lt_of_le (by decide : 11<3181) tlo)
  obtain ⟨d613,_,v,vpf,_,vlo,dv⟩ := shared
  have m613 : 613 ∈ P := mem (Nat.mem_primeFactors.mpr ⟨by norm_num,d613,hn0⟩) (by decide)
  exact False.elim (SharedDonor.impossible hP hbig he6 he hm E m307 m613 mt tlo dt
    (mem vpf (lt_of_lt_of_le (by decide : 11 < 18968671) vlo)) vlo dv)
