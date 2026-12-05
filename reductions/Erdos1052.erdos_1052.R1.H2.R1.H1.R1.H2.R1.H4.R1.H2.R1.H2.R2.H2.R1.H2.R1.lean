import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R2_H2_R1

/-! On the single-11 branch with 307, two additional simple primes and their suppliers are forced. -/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H2.R1.H2.R2.H2.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H2.R1.H2.R2.H2.R1.H2
-- Credit: @cbastean

/- Two forced simple primes on the 307 branch of the single-11 reduction. -/

namespace ElevenDonors

private theorem check_floor {c p K lo : ℕ} (except small factors : List ℕ)
    (good : ∀ d ∈ small, d.Prime ∧ d ≠ 2 ∧ d ≠ 11 ∧ d < c)
    (table : ∀ i : Fin K,
      let z := c*i.val-1
      z < lo ∨ z ∈ except ∨ (small.any fun d => decide (d ∣ i.val)) = true ∨
      (factors.any fun d => decide (1 < d ∧ d < z ∧ d ∣ z)) = true)
    (hp : p.Prime) (lb : lo ≤ p) (dv : c ∣ p+1)
    (hmin : ∀ d : ℕ, d.Prime → d ≠ 2 → d ∉ ({11} : Finset ℕ) → d ∣ p+1 → c ≤ d) :
    p ∈ except ∨ c*K-1 ≤ p := by
  obtain ⟨k, hk⟩ := dv
  have he : c*k-1 = p := by omega
  by_cases low : k<K
  · have t := table ⟨k,low⟩
    dsimp only at t
    rw [he] at t
    rcases t with h|h|h|h
    · omega
    · exact Or.inl h
    · obtain ⟨d,hm,hdiv⟩ := List.any_eq_true.mp h
      have dd := of_decide_eq_true hdiv
      obtain ⟨dp,d2,d11,dc⟩ := good d hm
      have hd : d ∣ p+1 := hk ▸ dd.trans (dvd_mul_left k c)
      have := hmin d dp d2 (by simpa using d11) hd
      omega
    · obtain ⟨d,_,hpr⟩ := List.any_eq_true.mp h
      obtain ⟨dl,du,dd⟩ := of_decide_eq_true hpr
      rcases (Nat.dvd_prime hp).mp dd with h|h <;> omega
  · have hh := Nat.mul_le_mul_left c (Nat.le_of_not_gt low)
    omega


set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem floor43 {p : ℕ} (hp : p.Prime) (lb : 3181 ≤ p) (dv : 43 ∣ p+1)
    (hmin : ∀ d : ℕ, d.Prime → d ≠ 2 → d ∉ ({11} : Finset ℕ) → d ∣ p+1 → 43 ≤ d) :
    p ∈ ([3697] : List ℕ) ∨ 5503 ≤ p := by
  exact check_floor (c:=43) (K:=128) (lo:=3181) [3697] [3, 5, 7, 13, 19, 23, 29, 31, 37, 41] [2, 3, 5]
    (by decide +kernel) (by decide +kernel) hp lb dv hmin


set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem floor127 {p : ℕ} (hp : p.Prime) (lb : 2 ≤ p) (dv : 127 ∣ p+1)
    (hmin : ∀ d : ℕ, d.Prime → d ≠ 2 → d ∉ ({11} : Finset ℕ) → d ∣ p+1 → 127 ≤ d) :
    p ∈ ([] : List ℕ) ∨ 32257 ≤ p := by
  exact check_floor (c:=127) (K:=254) (lo:=2) [] [3, 5, 7, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113] [2, 3, 5, 7, 11, 17, 37, 73]
    (by decide +kernel) (by decide +kernel) hp lb dv hmin


set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem floor241 {p : ℕ} (hp : p.Prime) (lb : 2 ≤ p) (dv : 241 ∣ p+1)
    (hmin : ∀ d : ℕ, d.Prime → d ≠ 2 → d ∉ ({11} : Finset ℕ) → d ∣ p+1 → 241 ≤ d) :
    p ∈ ([] : List ℕ) ∨ 58321 ≤ p := by
  exact check_floor (c:=241) (K:=242) (lo:=2) [] [3, 5, 7, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239] [2, 3, 5, 11, 13, 23, 41, 109]
    (by decide +kernel) (by decide +kernel) hp lb dv hmin


set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem floor307 {p : ℕ} (hp : p.Prime) (lb : 2 ≤ p) (dv : 307 ∣ p+1)
    (hmin : ∀ d : ℕ, d.Prime → d ≠ 2 → d ∉ ({11} : Finset ℕ) → d ∣ p+1 → 307 ≤ d) :
    p ∈ ([613] : List ℕ) ∨ 74293 ≤ p := by
  exact check_floor (c:=307) (K:=242) (lo:=2) [613] [3, 5, 7, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241] [2, 3, 5, 11, 13, 71]
    (by decide +kernel) (by decide +kernel) hp lb dv hmin


set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem floor613 {p : ℕ} (hp : p.Prime) (lb : 2 ≤ p) (dv : 613 ∣ p+1)
    (hmin : ∀ d : ℕ, d.Prime → d ≠ 2 → d ∉ ({11} : Finset ℕ) → d ∣ p+1 → 613 ≤ d) :
    p ∈ ([] : List ℕ) ∨ 4903 ≤ p := by
  exact check_floor (c:=613) (K:=8) (lo:=2) [] [3, 5, 7] [2, 3, 5]
    (by decide +kernel) (by decide +kernel) hp lb dv hmin


set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem floor5323 {p : ℕ} (hp : p.Prime) (lb : 2 ≤ p) (dv : 5323 ∣ p+1)
    (hmin : ∀ d : ℕ, d.Prime → d ≠ 2 → d ∉ ({11} : Finset ℕ) → d ∣ p+1 → 5323 ≤ d) :
    p ∈ ([] : List ℕ) ∨ 234211 ≤ p := by
  exact check_floor (c:=5323) (K:=44) (lo:=2) [] [3, 5, 7, 13, 17, 19, 23, 29, 31, 37, 41, 43] [2, 3, 5, 97]
    (by decide +kernel) (by decide +kernel) hp lb dv hmin

end ElevenDonors

namespace ElevenDonors
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R2
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R2_H2_R1

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem forced_pair {m e t : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (he6 : 6 ≤ e) (hm : 20 ≤ m) (he : e%4=2) (hm2 : m%4=2)
    (E : (2^m+1)*(1+11^e)*∏ p ∈ P,(p+1)=2^(m+1)*11^e*∏ p ∈ P,p)
    (h307 : 307∈P) (ht : t∈P) (tlo : 3181≤t) (d43 : 43∣t+1) :
    613∈P ∧ 967∈P := by
  classical
  let B (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)
  let weight (a b : Bool) (p : ℕ) : ℚ :=
    if p=3 then 8/5 else if p=5 then 6/5 else if p=61 then 62/61
    else if p=31 then 64/61
    else if p=7 then (8/7)*((308/307)*(if a then (614/613)*B 4903 else B 74293))
    else if p=307 then (308/307)*(if a then (614/613)*B 4903 else B 74293)
    else if p=613 then (614/613)*B 4903
    else if p=43 then (44/43)*B 5503
    else if p=127 then (128/127)*B 32257
    else if p=241 then (242/241)*B 58321
    else if p=967 then (if b then B 967 else 1)
    else if p=5323 then (5324/5323)*B 234211 else B p
  have weak (a b : Bool) {p : ℕ} (hp : p.Prime) :
      1 ≤ weight a b p ∧ weight a b p ≤ B p := by
    clear * - hp
    by_cases h3 : p=3
    · subst p
      cases a <;> cases b <;> norm_num [weight,B] at *
    by_cases h5 : p=5
    · subst p
      cases a <;> cases b <;> norm_num [weight,B] at *
    by_cases h61 : p=61
    · subst p
      cases a <;> cases b <;> norm_num [weight,B] at *
    by_cases h31 : p=31
    · subst p
      cases a <;> cases b <;> norm_num [weight,B] at *
    by_cases h7 : p=7
    · subst p
      cases a <;> cases b <;> norm_num [weight,B] at *
    by_cases h307 : p=307
    · subst p
      cases a <;> cases b <;> norm_num [weight,B] at *
    by_cases h613 : p=613
    · subst p
      cases a <;> cases b <;> norm_num [weight,B] at *
    by_cases h43 : p=43
    · subst p
      cases a <;> cases b <;> norm_num [weight,B] at *
    by_cases h127 : p=127
    · subst p
      cases a <;> cases b <;> norm_num [weight,B] at *
    by_cases h241 : p=241
    · subst p
      cases a <;> cases b <;> norm_num [weight,B] at *
    by_cases h967 : p=967
    · subst p
      cases a <;> cases b <;> norm_num [weight,B] at *
    by_cases h5323 : p=5323
    · subst p
      cases a <;> cases b <;> norm_num [weight,B] at *
    have hw : weight a b p = B p := by
      simp only [weight,if_neg h3,if_neg h5,if_neg h61,if_neg h31,if_neg h7,if_neg h307,if_neg h613,if_neg h43,if_neg h127,if_neg h241,if_neg h967,if_neg h5323]
    rw [hw]
    have h := one_add_le_B hp.two_le
    have h0 : 0 ≤ 1/(p:ℚ) := by positivity
    exact ⟨by dsimp [B]; linarith,le_rfl⟩
  have strong (a b : Bool) {p : ℕ} (hp : p.Prime) (ok : p=967 → b=true) :
      1+1/(p:ℚ) ≤ weight a b p ∧ weight a b p ≤ B p := by
    refine ⟨?_,(weak a b hp).2⟩
    clear * - hp ok
    by_cases h3 : p=3
    · subst p
      cases a <;> cases b <;> norm_num [weight,B] at *
    by_cases h5 : p=5
    · subst p
      cases a <;> cases b <;> norm_num [weight,B] at *
    by_cases h61 : p=61
    · subst p
      cases a <;> cases b <;> norm_num [weight,B] at *
    by_cases h31 : p=31
    · subst p
      cases a <;> cases b <;> norm_num [weight,B] at *
    by_cases h7 : p=7
    · subst p
      cases a <;> cases b <;> norm_num [weight,B] at *
    by_cases h307 : p=307
    · subst p
      cases a <;> cases b <;> norm_num [weight,B] at *
    by_cases h613 : p=613
    · subst p
      cases a <;> cases b <;> norm_num [weight,B] at *
    by_cases h43 : p=43
    · subst p
      cases a <;> cases b <;> norm_num [weight,B] at *
    by_cases h127 : p=127
    · subst p
      cases a <;> cases b <;> norm_num [weight,B] at *
    by_cases h241 : p=241
    · subst p
      cases a <;> cases b <;> norm_num [weight,B] at *
    by_cases h967 : p=967
    · subst p
      cases a <;> cases b <;> norm_num [weight,B] at *
    by_cases h5323 : p=5323
    · subst p
      cases a <;> cases b <;> norm_num [weight,B] at *
    have hw : weight a b p = B p := by
      simp only [weight,if_neg h3,if_neg h5,if_neg h61,if_neg h31,if_neg h7,if_neg h307,if_neg h613,if_neg h43,if_neg h127,if_neg h241,if_neg h967,if_neg h5323]
    rw [hw]
    exact one_add_le_B hp.two_le
  let layer (a b : Bool) (j K : ℕ) (E : Finset ℕ) : ℚ :=
    (∏ q ∈ E, weight a b q) * ((2^(K-1)*11^j : ℕ):ℚ)/(((2^(K-1)*11^j : ℕ):ℚ)-2)
  let cap (a b : Bool) : ℚ := layer a b 1 15 {43} * (layer a b 2 10 {241,967} *
    (layer a b 3 8 {5323} * (layer a b 4 3 ∅ * (161051/161048))))
  have sharp (a b : Bool) (miss : a=false ∨ b=false) :
      (1+1/(2:ℚ)^20)*(1+1/(11:ℚ)^6)*
      ((weight a b 3 * weight a b 7 * weight a b 31 * weight a b 127)*(2048/2047)*cap a b) < 2 := by
    clear * - miss
    cases a <;> cases b <;> norm_num [weight,B,cap,layer] at *
  let a := decide (613∈P)
  let b := decide (967∈P)
  let W := weight a b
  have hb {p : ℕ} (hp : p∈P) : 1+1/(p:ℚ) ≤ W p ∧ W p ≤ B p := by
    apply strong _ _ (hP p hp).1
    rintro rfl
    exact decide_eq_true hp
  have bd {p k : ℕ} (hp : p∈P) (hk : 2≤k) (hk' : k≤p) : W p ≤ B k :=
    (hb hp).2.trans (B_anti hk hk')
  have hK := prime_dvd_prime_pow (e:=e) (z:=11) (by decide)
  have nz {c : ℕ} (h : c≠11) : c ∉ ({11} : Finset ℕ) := by simpa
  obtain ⟨_,s2,s3,s4,_,s6,_,s8⟩ := facts hP hK E
  obtain ⟨d61,m61,_⟩ := z11_61_31 hP he E
  have d5 := five_dvd_two_pow_add_one hm2
  have m5 := s2 5 (by decide) (by decide) (nz (by decide)) d5
  by_contra no
  have miss : a=false ∨ b=false := by
    by_cases ha : 613∈P
    · exact Or.inr (decide_eq_false (fun h => no ⟨ha,h⟩))
    · exact Or.inl (decide_eq_false ha)
  apply graham_contra_six (z:=11) hP (by decide) hm he6 E W (fun _ hp => hb hp) _
    (by exact ⟨(weak a b (by decide : Nat.Prime 3)).1,(weak a b (by decide : Nat.Prime 7)).1,
      (weak a b (by decide : Nat.Prime 31)).1,(weak a b (by decide : Nat.Prime 127)).1⟩)
    (fun L hL hs _ => leaf_bound W (fun q hq => weak a b hq) hL hs) (sharp a b miss)
  intro p hp c hc hcd hmin hne
  by_cases small : c ∈ ({3,5,61,31,7,307,613,43,127,241,967,5323} : Finset ℕ)
  · simp only [Finset.mem_insert,Finset.mem_singleton] at small
    rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [s3 3 (by decide) (by decide) (nz (by decide)) p hp 5 m5 hcd (by decide)]
      norm_num [W,weight]
    · exact absurd hcd (s4 5 (by decide) (by decide) (nz (by decide)) d5 p hp)
    · exact absurd hcd (s8 61 (by decide) (by decide) (nz (by decide)) d61 p hp)
    · rw [s3 31 (by decide) (by decide) (nz (by decide)) p hp 61 m61 hcd (by decide)]
      norm_num [W,weight]
    · rw [s3 7 (by decide) (by decide) (nz (by decide)) p hp 307 h307 hcd (by decide)]
      norm_num [W,weight]
    · have fl := floor307 (hP p hp).1 (hP p hp).1.two_le hcd hmin
      change (1+1/(307:ℚ))*W p ≤ (308/307)*(if a then (614/613)*B 4903 else B 74293)
      rw [show 1+1/(307:ℚ)=308/307 by norm_num]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      by_cases h : p=613
      · subst p
        have ha : a=true := decide_eq_true hp
        simp [ha,W,weight]
      · have large : 74293 ≤ p := fl.resolve_left (by simpa using h)
        have z := bd hp (by decide : 2 ≤ 74293) large
        cases a <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
          first | exact z | exact z.trans (by norm_num [B])
    · have fl := floor613 (hP p hp).1 (hP p hp).1.two_le hcd hmin
      have large : 4903 ≤ p := fl.resolve_left (by simp)
      change (1+1/(613:ℚ))*W p ≤ (614/613)*B 4903
      rw [show 1+1/(613:ℚ)=614/613 by norm_num]
      exact mul_le_mul_of_nonneg_left (bd hp (by decide) large) (by norm_num)
    · have same := s3 43 (by decide) (by decide) (nz (by decide)) p hp t ht hcd d43
      have fl := floor43 (hP p hp).1 (same ▸ tlo) hcd hmin
      have bad : p≠3697 := by
        rintro rfl
        exact s6 43 (by decide) (by decide) (nz (by decide)) 3697 hp (by decide)
      have large := fl.resolve_left (by simpa using bad)
      change (1+1/(43:ℚ))*W p ≤ (44/43)*B 5503
      rw [show 1+1/(43:ℚ)=44/43 by norm_num]
      exact mul_le_mul_of_nonneg_left (bd hp (by decide) large) (by norm_num)
    · have fl := floor127 (hP p hp).1 (hP p hp).1.two_le hcd hmin
      have large : 32257 ≤ p := fl.resolve_left (by simp)
      change (1+1/(127:ℚ))*W p ≤ (128/127)*B 32257
      rw [show 1+1/(127:ℚ)=128/127 by norm_num]
      exact mul_le_mul_of_nonneg_left (bd hp (by decide) large) (by norm_num)
    · have fl := floor241 (hP p hp).1 (hP p hp).1.two_le hcd hmin
      have large : 58321 ≤ p := fl.resolve_left (by simp)
      change (1+1/(241:ℚ))*W p ≤ (242/241)*B 58321
      rw [show 1+1/(241:ℚ)=242/241 by norm_num]
      exact mul_le_mul_of_nonneg_left (bd hp (by decide) large) (by norm_num)
    · have yes : b=true := decide_eq_true hc
      exact (hne (by simp [W,weight,yes,B])).elim
    · have fl := floor5323 (hP p hp).1 (hP p hp).1.two_le hcd hmin
      have large : 234211 ≤ p := fl.resolve_left (by simp)
      change (1+1/(5323:ℚ))*W p ≤ (5324/5323)*B 234211
      rw [show 1+1/(5323:ℚ)=5324/5323 by norm_num]
      exact mul_le_mul_of_nonneg_left (bd hp (by decide) large) (by norm_num)
  · have hw : W c=B c := by
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at small
      rcases small with ⟨h3,h5,h61,h31,h7,h307,h613,h43,h127,h241,h967,h5323⟩
      simp [W,weight,h3,h5,h61,h31,h7,h307,h613,h43,h127,h241,h967,h5323]
    exact (hne hw).elim

end ElevenDonors


namespace ElevenDonors

private theorem reduce_period {b e p T : ℕ} (per : b^T ≡ 1 [MOD p])
    (dv : p ∣ b^e+1) : p ∣ b^(e%T)+1 := by
  have eq : b^e ≡ b^(e%T) [MOD p] := by
    calc b^e = b^(e%T)*(b^T)^(e/T) := by rw [←pow_mul,←pow_add,Nat.mod_add_div]
         _ ≡ b^(e%T)*1^(e/T) [MOD p] := (per.pow _).mul_left _
         _ = b^(e%T) := by simp
  exact Nat.modEq_zero_iff_dvd.mp ((eq.add_right 1).symm.trans (Nat.modEq_zero_iff_dvd.mpr dv))

private theorem requires_three {b e : ℕ} (per : b^612 ≡ 1 [MOD 613])
    (small : ∀ i : Fin 612, 613 ∣ b^i.val+1 → 3 ∣ i.val) (dv : 613 ∣ b^e+1) : 3 ∣ e := by
  obtain ⟨k,h⟩ := small ⟨e%612,Nat.mod_lt _ (by decide)⟩ (reduce_period per dv)
  change e%612=3*k at h
  have := Nat.mod_add_div e 612
  exact ⟨k+204*(e/612),by omega⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 1800000 in
theorem outside613 {e : ℕ} (h : ¬3∣e) : ¬613∣2^e+1 ∧ ¬613∣11^e+1 := by
  constructor
  · exact fun d => h (requires_three (by decide +kernel : 2^612 ≡ 1 [MOD 613]) (by decide +kernel) d)
  · exact fun d => h (requires_three (by decide +kernel : 11^612 ≡ 1 [MOD 613]) (by decide +kernel) d)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 1800000 in
theorem outside967 (e : ℕ) : ¬967∣2^e+1 ∧ ¬967∣11^e+1 := by
  have a : ∀ i : Fin 483, ¬967 ∣ 2^i.val+1 := by decide +kernel
  have b : ∀ i : Fin 161, ¬967 ∣ 11^i.val+1 := by decide +kernel
  exact ⟨fun d => a ⟨e%483,Nat.mod_lt _ (by decide)⟩ (reduce_period (by decide +kernel : 2^483 ≡ 1 [MOD 967]) d),
         fun d => b ⟨e%161,Nat.mod_lt _ (by decide)⟩ (reduce_period (by decide : 11^161 ≡ 1 [MOD 967]) d)⟩

private theorem lift_seed (x d e : ℕ) (h : e=d*(2*(e/(2*d))+1)) : x^d+1∣x^e+1 := by
  conv_rhs => rw [h,pow_mul]
  simpa using (show Odd (2*(e/(2*d))+1) from ⟨_,rfl⟩).nat_add_dvd_pow_add_pow (x:=x^d) (y:=1)

theorem thirteen_of_three {e : ℕ} (r : e%4=2) (h : 3∣e) : 13∣2^e+1 :=
  (by decide : 13∣(2:ℕ)^(6:ℕ)+1).trans (lift_seed 2 6 e (by omega))

end ElevenDonors

/- Numerical bounds on simultaneous and individual suppliers of 613 and 967. -/
namespace ElevenDonors

private theorem gap {q c K : ℕ} (bad except factors : List ℕ) (hp : q.Prime)
    (dv : c∣q+1) (ban : ∀ d∈bad, ¬d∣q+1)
    (table : ∀ i : Fin K, let z := c*i.val-1
      z<2 ∨ z∈except ∨ (bad.any fun d => decide (d∣i.val))=true ∨
      (factors.any fun d => decide (1<d ∧ d<z ∧ d∣z))=true) :
    q∈except ∨ c*K-1≤q := by
  obtain ⟨k,hk⟩ := dv
  have he : c*k-1=q := by omega
  by_cases lt : k<K
  · have t := table ⟨k,lt⟩
    dsimp only at t
    rw [he] at t
    rcases t with h|h|h|h
    · exact False.elim ((not_lt_of_ge hp.two_le) h)
    · exact Or.inl h
    · obtain ⟨d,hm,dd⟩ := List.any_eq_true.mp h
      exact False.elim (ban d hm (hk ▸ (of_decide_eq_true dd).trans (dvd_mul_left k c)))
    · obtain ⟨d,_,hh⟩ := List.any_eq_true.mp h
      obtain ⟨l,u,dd⟩ := of_decide_eq_true hh
      rcases (Nat.dvd_prime hp).mp dd with z|z <;> omega
  · have hh := Nat.mul_le_mul_left c (Nat.le_of_not_gt lt)
    omega


set_option maxRecDepth 16000 in
theorem actual613 {q : ℕ} (hp : q.Prime) (dv : 613∣q+1)
    (ban : ∀ d∈([3, 5, 7, 13, 61] : List ℕ), ¬d∣q+1) : q∈([4903] : List ℕ) ∨ 23293≤q :=
  gap (c:=613) (K:=38) [3, 5, 7, 13, 61] [4903] [2, 3, 5] hp dv ban (by decide +kernel)


set_option maxRecDepth 16000 in
theorem actual967 {q : ℕ} (hp : q.Prime) (dv : 967∣q+1)
    (ban : ∀ d∈([3, 5, 7, 13, 61] : List ℕ), ¬d∣q+1) : q∈([1933] : List ℕ) ∨ 141181≤q :=
  gap (c:=967) (K:=146) [3, 5, 7, 13, 61] [1933] [2, 3, 5, 7, 11, 13, 23, 157, 163, 167] hp dv ban (by decide +kernel)


set_option maxRecDepth 16000 in
theorem actual592771 {q : ℕ} (hp : q.Prime) (dv : 592771∣q+1)
    (ban : ∀ d∈([3, 5, 7, 13, 61] : List ℕ), ¬d∣q+1) : q∈([] : List ℕ) ∨ 18968671≤q :=
  gap (c:=592771) (K:=32) [3, 5, 7, 13, 61] [] [2, 3, 7, 17] hp dv ban (by decide +kernel)

end ElevenDonors

namespace ElevenDonors
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1

set_option maxRecDepth 16000 in
theorem witnesses {m e t : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (he6 : 6 ≤ e) (hm : 20 ≤ m) (he : e%4=2) (hm2 : m%4=2)
    (E : (2^m+1)*(1+11^e)*∏ p ∈ P,(p+1)=2^(m+1)*11^e*∏ p ∈ P,p)
    (h307 : 307∈P) (ht : t∈P) (tlo : 3181≤t) (d43 : 43∣t+1)
    (h13 : 13∉P) (e3 : ¬3∣e) :
    613∈P ∧ 967∈P ∧ ∃ x∈P, ∃ y∈P, 613∣x+1 ∧ 967∣y+1 ∧
    (x=4903 ∨ 23293≤x) ∧ (y=1933 ∨ 141181≤y) ∧ (x=y → 18968671≤x) := by
  obtain ⟨p613,p967⟩ := forced_pair hP he6 hm he hm2 E h307 ht tlo d43
  have hK := prime_dvd_prime_pow (e:=e) (z:=11) (by decide)
  have nz {c : ℕ} (h : c≠11) : c ∉ ({11} : Finset ℕ) := by simpa
  obtain ⟨s1,s2,s3,s4,_,_,_,s8⟩ := facts hP hK E
  obtain ⟨d61,_,_⟩ := z11_61_31 hP he E
  have d5 := five_dvd_two_pow_add_one hm2
  have m5 := s2 5 (by decide) (by decide) (nz (by decide)) d5
  have m3 : ¬3∣m := fun hd => h13 (s2 13 (by decide) (by decide) (nz (by decide)) (thirteen_of_three hm2 hd))
  have supplier {c : ℕ} (pr : c.Prime) (hc : c∈P) (no2 : ¬c∣2^m+1) (no11 : ¬c∣11^e+1) :
      ∃ q∈P, c∣q+1 := by
    have dv : c ∣ 2^(m+1)*11^e*∏ q∈P,q :=
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun q => q) hc) _
    rw [←E] at dv
    rcases pr.dvd_mul.mp dv with seed|odd
    · rcases pr.dvd_mul.mp seed with hd|hd
      · exact False.elim (no2 hd)
      · exact False.elim (no11 (by simpa only [Nat.add_comm] using hd))
    · exact (Prime.dvd_finsetProd_iff pr.prime _).mp odd
  obtain ⟨x,hx,dx⟩ := supplier (by norm_num : Nat.Prime 613) p613 (outside613 m3).1 (outside613 e3).2
  obtain ⟨y,hy,dy⟩ := supplier (by norm_num : Nat.Prime 967) p967 (outside967 m).1 (outside967 e).2
  have ban {q : ℕ} (hq : q∈P) (large : 307<q) :
      ∀ d∈([3,5,7,13,61] : List ℕ), ¬d∣q+1 := by
    intro d hd dv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl
    · have := s3 3 (by decide) (by decide) (nz (by decide)) q hq 5 m5 dv (by decide)
      omega
    · exact s4 5 (by decide) (by decide) (nz (by decide)) d5 q hq dv
    · have := s3 7 (by decide) (by decide) (nz (by decide)) q hq 307 h307 dv (by decide)
      omega
    · exact h13 (s1 13 (by decide) (by decide) (nz (by decide)) q hq dv)
    · exact s8 61 (by decide) (by decide) (nz (by decide)) d61 q hq dv
  have bx := ban hx (by have := Nat.le_of_dvd (Nat.succ_pos x) dx; omega)
  have by' := ban hy (by have := Nat.le_of_dvd (Nat.succ_pos y) dy; omega)
  refine ⟨p613,p967,x,hx,y,hy,dx,dy,?_,?_,?_⟩
  · simpa using actual613 (hP x hx).1 dx bx
  · simpa using actual967 (hP y hy).1 dy by'
  · rintro rfl
    have dc : 592771∣x+1 := (by decide : Nat.Coprime 613 967).mul_dvd_of_dvd_of_dvd dx dy
    exact (actual592771 (hP x hx).1 dc bx).resolve_left (by simp)

end ElevenDonors


namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R2_H2_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R2

/-- A single simple prime supplies both 613 and 967. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=11) →
    22 ≤ n.factorization 11 → n.factorization 11 % 4 = 2 →
    ¬3 ∣ n.factorization 11 → ¬5 ∣ n.factorization 11 → ¬7 ∣ n.factorization 11 →
    20 ≤ padicValNat 2 n → padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    7 ∣ n → ¬13 ∣ n → 43 ∣ n → 307 ∣ n → 127 ∣ n → 241 ∣ n →
    (∃ t ∈ n.primeFactors, n.factorization t=1 ∧ 3181 ≤ t ∧ 43 ∣ t+1 ∧ ¬7 ∣ t+1) →
    (∃ x ∈ n.primeFactors, n.factorization x=1 ∧ 127 ∣ x+1) →
    (∃ y ∈ n.primeFactors, n.factorization y=1 ∧ 241 ∣ y+1) →
    (613∣n ∧ 967∣n ∧ ∃ q∈n.primeFactors, n.factorization q=1 ∧ 18968671≤q ∧ 592771∣q+1) → padicValNat 2 n ≤ A

/-- Two distinct simple primes supply 613 and 967. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=11) →
    22 ≤ n.factorization 11 → n.factorization 11 % 4 = 2 →
    ¬3 ∣ n.factorization 11 → ¬5 ∣ n.factorization 11 → ¬7 ∣ n.factorization 11 →
    20 ≤ padicValNat 2 n → padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    7 ∣ n → ¬13 ∣ n → 43 ∣ n → 307 ∣ n → 127 ∣ n → 241 ∣ n →
    (∃ t ∈ n.primeFactors, n.factorization t=1 ∧ 3181 ≤ t ∧ 43 ∣ t+1 ∧ ¬7 ∣ t+1) →
    (∃ x ∈ n.primeFactors, n.factorization x=1 ∧ 127 ∣ x+1) →
    (∃ y ∈ n.primeFactors, n.factorization y=1 ∧ 241 ∣ y+1) →
    (613∣n ∧ 967∣n ∧ ∃ x∈n.primeFactors, ∃ y∈n.primeFactors,
      x≠y ∧ n.factorization x=1 ∧ n.factorization y=1 ∧ 613∣x+1 ∧ 967∣y+1 ∧
      (x=4903 ∨ 23293≤x) ∧ (y=1933 ∨ 141181≤y)) → padicValNat 2 n ≤ A

theorem recover (original : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R2_H2_R1.H2) : H1 ∧ H2 := by
  obtain ⟨A,h⟩ := original
  constructor <;> refine ⟨A,?_⟩ <;> intro n hn hu e22 he e3 e5 e7 hbig hm h20 h28 hn7 hn13 hn43 h307 h127 h241 ht hx hy _ <;> exact h n hn hu e22 he e3 e5 e7 hbig hm h20 h28 hn7 hn13 hn43 h307 h127 h241 ht hx hy

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R2_H2_R1.H2 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B,?_⟩
  intro n hn hu e22 he e3 e5 e7 hbig hm h20 h28 hn7 hn13 hn43 h307 h127 h241 ht hx hy
  have shared := hA n hn hu e22 he e3 e5 e7 hbig hm h20 h28 hn7 hn13 hn43 h307 h127 h241 ht hx hy
  have separate := hB n hn hu e22 he e3 e5 e7 hbig hm h20 h28 hn7 hn13 hn43 h307 h127 h241 ht hx hy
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
  have pf {q : ℕ} (h : q ∈ P) : q ∈ n.primeFactors := Finset.mem_of_mem_erase (Finset.mem_filter.mp h).1
  have ne11 {q : ℕ} (h : q ∈ P) : q ≠ 11 := by simpa only [Finset.mem_singleton] using (Finset.mem_filter.mp h).2
  have simple {q : ℕ} (h : q ∈ P) : n.factorization q=1 := hs (pf h) (hP q h).2 (ne11 h)
  have mem {q : ℕ} (hq : q ∈ n.primeFactors) (h : 11<q) : q ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ne_of_gt (lt_trans (by decide : 2<11) h),hq⟩,by simpa only [Finset.mem_singleton] using (ne_of_gt h)⟩
  obtain ⟨t,htp,_,tlo,dt,_⟩ := ht
  have m307 : 307∈P := mem (Nat.mem_primeFactors.mpr ⟨by norm_num,h307,hn0⟩) (by decide)
  have mt : t∈P := mem htp (lt_of_lt_of_le (by decide : 11<3181) tlo)
  have no13 : 13∉P := fun h => hn13 (Nat.dvd_of_mem_primeFactors (pf h))
  obtain ⟨p613,p967,x,xP,y,yP,dx,dy,gx,gy,common⟩ :=
    ElevenDonors.witnesses hP he6 hbig he hm E m307 mt tlo dt no13 e3
  have d613 := Nat.dvd_of_mem_primeFactors (pf p613)
  have d967 := Nat.dvd_of_mem_primeFactors (pf p967)
  by_cases same : x=y
  · subst y
    have d : 592771∣x+1 := (by decide : Nat.Coprime 613 967).mul_dvd_of_dvd_of_dvd dx dy
    exact (shared ⟨d613,d967,x,pf xP,simple xP,common rfl,d⟩).trans (le_max_left _ _)
  · exact (separate ⟨d613,d967,x,pf xP,y,pf yP,same,simple xP,simple yP,dx,dy,gx,gy⟩).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R2_H2_R1_H2_R1
