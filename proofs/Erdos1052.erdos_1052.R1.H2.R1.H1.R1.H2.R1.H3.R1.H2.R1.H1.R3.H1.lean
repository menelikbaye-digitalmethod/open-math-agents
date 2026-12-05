import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R3

/-! The Graham bound in the even-five-exponent reduction.

Direct proof handed off by @kaleidoKurt in event note #257850.

If five is the sole repeated odd prime and its exponent exceeds two and is
two modulo four, the exponent of two must also be two modulo four. The five
component supplies 13. A marked Graham path therefore bounds the prime
supplying 3 by 7904. The already proved low two-adic class exclusions then
rule out every large multiple of four. The remaining small powers are checked
directly. MacChan1203 stated this target and gave an independent analytic
argument in event note 237744. The registered valuation exclusions, path
bounds and estimates on the leaves extend work by Adam M. Carter and Graham.
https://github.com/lefttosolve2/open-math-agents/pull/49842
https://doi.org/10.1080/00150517.1989.12429544
-/

/- A bounded supplier of 3 when the five-component consumes 13. The marked
weight at 3 increases the Graham bound by 7906/7904. The geometric-tail and
Graham path estimates are due to adammcarter. -/
-- Uses note #257850
namespace EvenMarkedThirteen
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

private def B (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)
private def W (p : ℕ) : ℚ :=
  if p=3 then (4/3)*(7906/7904) else
  if p=7 then 2004/1625 else
  if p=13 then 3507/3250 else
  if p=19 then 56/51 else
  if p=31 then 224/213 else
  if p=37 then 266/255 else
  if p=61 then 217/213 else
  if p=73 then 259/255 else
  if p=79 then 1280/1251 else
  if p=127 then 112/111 else
  if p=157 then 1264/1251 else
  if p=199 then 1400/1389 else
  if p=313 then 1256/1251 else
  if p=397 then 1393/1389 else
  if p=487 then 4880/4869 else
  B p

private theorem wf {p : ℕ} (hp : 2≤p) : 1+1/(p:ℚ)≤W p ∧ W p≤B p := by
  by_cases hx : p∈({3,7,13,19,31,37,61,73,79,127,157,199,313,397,487} : Finset ℕ)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num [W,B]
  · simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hx
    obtain ⟨h3,h7,h13,h19,h31,h37,h61,h73,h79,h127,h157,h199,h313,h397,h487⟩ := hx
    simpa [W,B,h3,h7,h13,h19,h31,h37,h61,h73,h79,h127,h157,h199,h313,h397,h487] using And.intro (one_add_le_B hp) (le_refl (B p))

private theorem nonneg {p : ℕ} (hp : 2≤p) : 0≤W p := by
  have h₁ := (wf hp).1
  have h₂ : (0:ℚ)≤1/(p:ℚ) := by positivity
  linarith

private theorem lw {p c q : ℕ} (X : Finset ℕ) (hc : 0<c)
    (hp : p.Prime) (hd : c∣p+1) (h3 : ¬3∣p+1)
    (chk : ∀ k : Fin (q/c+1), (c*k.val-1).Prime → ¬3∣(c*k.val-1)+1 →
       c*k.val-1∈X) : p∈X ∨ q≤p := by
  by_cases hl : q≤p
  · exact Or.inr hl
  obtain ⟨k,he⟩ := hd
  have hle : k≤q/c := (Nat.le_div_iff_mul_le hc).mpr (by rw [Nat.mul_comm]; omega)
  have heq : c*k-1=p := by omega
  have z := chk ⟨k,by omega⟩
  change (c*k-1).Prime → ¬3∣(c*k-1)+1 → c*k-1∈X at z
  rw [heq] at z
  exact Or.inl (z hp h3)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem step {p c : ℕ} (hp : p.Prime) (h3 : ¬3∣p+1)
    (h13 : 13∣p+1 → 1001≤p) (hd : c∣p+1) (hsp : W c≠B c) :
       (1+1/(c:ℚ))*W p ≤ W c := by
  by_cases hx : c∈({3,7,13,19,31,37,61,73,79,127,157,199,313,397,487} : Finset ℕ)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (h3 hd).elim
    · rcases lw (q:=97) {13} (by decide) hp hd h3 (by intro k; fin_cases k <;> norm_num) with hh | hh
      · simp only [Finset.mem_singleton] at hh
        rcases hh with rfl
        norm_num [W,B]
      · have hab := (wf hp.two_le).2.trans (B_anti (by decide : 2≤97) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/7)).trans (by norm_num [W,B])
    · have hab := (wf hp.two_le).2.trans (B_anti (by decide : 2≤1001) (h13 hd))
      exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/13)).trans (by norm_num [W,B])
    · rcases lw (q:=151) {37} (by decide) hp hd h3 (by intro k; fin_cases k <;> norm_num) with hh | hh
      · simp only [Finset.mem_singleton] at hh
        rcases hh with rfl
        norm_num [W,B]
      · have hab := (wf hp.two_le).2.trans (B_anti (by decide : 2≤151) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/19)).trans (by norm_num [W,B])
    · rcases lw (q:=433) {61} (by decide) hp hd h3 (by intro k; fin_cases k <;> norm_num) with hh | hh
      · simp only [Finset.mem_singleton] at hh
        rcases hh with rfl
        norm_num [W,B]
      · have hab := (wf hp.two_le).2.trans (B_anti (by decide : 2≤433) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/31)).trans (by norm_num [W,B])
    · rcases lw (q:=739) {73} (by decide) hp hd h3 (by intro k; fin_cases k <;> norm_num) with hh | hh
      · simp only [Finset.mem_singleton] at hh
        rcases hh with rfl
        norm_num [W,B]
      · have hab := (wf hp.two_le).2.trans (B_anti (by decide : 2≤739) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/37)).trans (by norm_num [W,B])
    · rcases lw (q:=853) {487} (by decide) hp hd h3 (by intro k; fin_cases k <;> norm_num) with hh | hh
      · simp only [Finset.mem_singleton] at hh
        rcases hh with rfl
        norm_num [W,B]
      · have hab := (wf hp.two_le).2.trans (B_anti (by decide : 2≤853) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/61)).trans (by norm_num [W,B])
    · rcases lw (q:=1021) ∅ (by decide) hp hd h3 (by intro k; fin_cases k <;> norm_num) with hh | hh
      · exact (Finset.notMem_empty p hh).elim
      · have hab := (wf hp.two_le).2.trans (B_anti (by decide : 2≤1021) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/73)).trans (by norm_num [W,B])
    · rcases lw (q:=631) {157} (by decide) hp hd h3 (by intro k; fin_cases k <;> norm_num) with hh | hh
      · simp only [Finset.mem_singleton] at hh
        rcases hh with rfl
        norm_num [W,B]
      · have hab := (wf hp.two_le).2.trans (B_anti (by decide : 2≤631) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/79)).trans (by norm_num [W,B])
    · rcases lw (q:=1777) ∅ (by decide) hp hd h3 (by intro k; fin_cases k <;> norm_num) with hh | hh
      · exact (Finset.notMem_empty p hh).elim
      · have hab := (wf hp.two_le).2.trans (B_anti (by decide : 2≤1777) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/127)).trans (by norm_num [W,B])
    · rcases lw (q:=5023) {313} (by decide) hp hd h3 (by intro k; fin_cases k <;> norm_num) with hh | hh
      · simp only [Finset.mem_singleton] at hh
        rcases hh with rfl
        norm_num [W,B]
      · have hab := (wf hp.two_le).2.trans (B_anti (by decide : 2≤5023) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/157)).trans (by norm_num [W,B])
    · rcases lw (q:=6367) {397} (by decide) hp hd h3 (by intro k; fin_cases k <;> norm_num) with hh | hh
      · simp only [Finset.mem_singleton] at hh
        rcases hh with rfl
        norm_num [W,B]
      · have hab := (wf hp.two_le).2.trans (B_anti (by decide : 2≤6367) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/199)).trans (by norm_num [W,B])
    · rcases lw (q:=2503) ∅ (by decide) hp hd h3 (by intro k; fin_cases k <;> norm_num) with hh | hh
      · exact (Finset.notMem_empty p hh).elim
      · have hab := (wf hp.two_le).2.trans (B_anti (by decide : 2≤2503) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/313)).trans (by norm_num [W,B])
    · rcases lw (q:=5557) ∅ (by decide) hp hd h3 (by intro k; fin_cases k <;> norm_num) with hh | hh
      · exact (Finset.notMem_empty p hh).elim
      · have hab := (wf hp.two_le).2.trans (B_anti (by decide : 2≤5557) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/397)).trans (by norm_num [W,B])
    · rcases lw (q:=9739) ∅ (by decide) hp hd h3 (by intro k; fin_cases k <;> norm_num) with hh | hh
      · exact (Finset.notMem_empty p hh).elim
      · have hab := (wf hp.two_le).2.trans (B_anti (by decide : 2≤9739) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/487)).trans (by norm_num [W,B])
  · simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hx
    obtain ⟨h3,h7,h13,h19,h31,h37,h61,h73,h79,h127,h157,h199,h313,h397,h487⟩ := hx
    exact (hsp (by simp [W,h3,h7,h13,h19,h31,h37,h61,h73,h79,h127,h157,h199,h313,h397,h487])).elim

private theorem fixed_slice {u K : ℕ} (Q X : Finset ℕ) (hu : 3≤u)
    (hp : ∀ p∈Q, p.Prime) (hf : ∀ p∈Q, ∃ k, 1≤k ∧ p+1=2^k*u)
    (hx : ∀ k : Fin (K+1), 1 ≤ k.val → (2^k.val*u-1).Prime → 2^k.val*u-1 ∈ X)
    (hx2 : ∀ p∈X, 2≤p) :
    ∏ p∈Q,W p ≤ (∏ p∈X,W p) * (((2^K*u:ℕ):ℚ)/(((2^K*u:ℕ):ℚ)-2)) := by
  classical
  choose! KP h using hf
  let S := Q.filter (fun p => KP p ≤ K)
  let T := Q.filter (fun p => ¬ KP p ≤ K)
  have hsub : S ⊆ X := by
    intro p hs
    obtain ⟨hq,hk⟩ := Finset.mem_filter.mp hs
    obtain ⟨hpos,he⟩ := h p hq
    have heq : 2^(KP p)*u-1 = p := by omega
    have hh := hx ⟨KP p,by omega⟩ hpos
    change (2^(KP p)*u-1).Prime → 2^(KP p)*u-1∈X at hh
    rw [heq] at hh
    exact hh (hp p hq)
  have hsmall := Finset.prod_le_prod_of_subset_of_one_le (f:=W) hsub
    (fun p hs => nonneg (hp p (Finset.mem_filter.mp hs).1).two_le)
    (fun p hp' _ => by
      have hq := (wf (hx2 p hp')).1
      have ho : (0:ℚ)≤1/(p:ℚ) := by positivity
      exact (show (1:ℚ)≤1+1/(p:ℚ) by linarith).trans hq)
  have hpow : 1≤(2:ℕ)^K := Nat.one_le_pow _ _ (by decide)
  have hu' : 3≤2^K*u := by nlinarith
  have htail := fiber_bound hu' T (by
    intro p ht
    obtain ⟨hq,hk⟩ := Finset.mem_filter.mp ht
    obtain ⟨_,he⟩ := h p hq
    refine ⟨KP p-K,by omega,?_⟩
    have hadd : KP p=(KP p-K)+K := by omega
    conv_lhs => rw [he,hadd,pow_add]
    ring)
  have wt : (∏ p∈T,W p) ≤ ∏ p∈T,B p := Finset.prod_le_prod (fun p ht => by
    have h₁ := (wf (hp p (Finset.mem_filter.mp ht).1).two_le).1
    have h₂ : (0:ℚ)≤1/(p:ℚ) := by positivity
    linarith) (fun p ht => (wf (hp p (Finset.mem_filter.mp ht).1).two_le).2)
  have hh := mul_le_mul hsmall (wt.trans htail)
    (Finset.prod_nonneg fun p ht => nonneg (hp p (Finset.mem_filter.mp ht).1).two_le)
    (Finset.prod_nonneg fun p hx => nonneg (hx2 p hx))
  change (∏ p ∈ Q with KP p ≤ K, W p)*(∏ p ∈ Q with ¬ KP p ≤ K,W p) ≤ _ at hh
  rwa [Finset.prod_filter_mul_prod_filter_not] at hh

private def Bound (i : ℕ) (A : ℚ) : Prop :=
  ∀ Q : Finset ℕ, (∀ p∈Q,p.Prime) →
    (∀ p∈Q,∃ k j,1≤k ∧ i≤j ∧ p+1=2^k*5^j) → ∏p∈Q,W p ≤ A

private theorem merge {i : ℕ} {A C : ℚ} (hA : 0≤A)
    (first : ∀ Q : Finset ℕ, (∀p∈Q,p.Prime) →
       (∀p∈Q, ∃ k,1≤k ∧ p+1=2^k*5^i) → ∏ p∈Q,W p ≤ A)
    (rest : Bound (i+1) C) : Bound i (A*C) := by
  intro Q hp hf
  choose! K J h using hf
  let S := Q.filter (fun p => J p=i)
  let T := Q.filter (fun p => ¬J p=i)
  have hs := first S (fun p hh => hp p (Finset.mem_filter.mp hh).1) (by
    intro p hh
    obtain ⟨hq,hj⟩ := Finset.mem_filter.mp hh
    exact ⟨K p, (h p hq).1, by rw [←hj]; exact (h p hq).2.2⟩)
  have ht := rest T (fun p hh => hp p (Finset.mem_filter.mp hh).1) (by
    intro p hh
    obtain ⟨hq,hj⟩ := Finset.mem_filter.mp hh
    obtain ⟨hk,hj',he⟩ := h p hq
    exact ⟨K p,J p,hk,by omega,he⟩)
  have hh := mul_le_mul hs ht
    (Finset.prod_nonneg fun p hh => nonneg (hp p (Finset.mem_filter.mp hh).1).two_le) hA
  change (∏p ∈ Q with J p=i,W p)*(∏p ∈ Q with ¬J p=i,W p) ≤ _ at hh
  rwa [Finset.prod_filter_mul_prod_filter_not] at hh

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem smooth : Bound 1 ((601295421440000/534052262626119)*((640000/634773)*((1000000000/994755249)*((488281250/487207539)*((12500/12499)*((244140625/244117188)*(78125/78122))))))) := by
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=11) Q {19,79,1279,5119} (by decide : 3≤5^1) hp hf (by intro k; fin_cases k <;> norm_num) (by decide)
    exact h.trans (by norm_num [W,B])
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=8) Q {199} (by decide : 3≤5^2) hp hf (by intro k; fin_cases k <;> norm_num) (by decide)
    exact h.trans (by norm_num [W,B])
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=6) Q {499,1999} (by decide : 3≤5^3) hp hf (by intro k; fin_cases k <;> norm_num) (by decide)
    exact h.trans (by norm_num [W,B])
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=4) Q {1249,4999} (by decide : 3≤5^4) hp hf (by intro k; fin_cases k <;> norm_num) (by decide)
    exact h.trans (by norm_num [W,B])
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=3) Q ∅ (by decide : 3≤5^5) hp hf (by intro k; fin_cases k <;> norm_num) (by decide)
    exact h.trans (by norm_num [W,B])
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=2) Q {31249} (by decide : 3≤5^6) hp hf (by intro k; fin_cases k <;> norm_num) (by decide)
    exact h.trans (by norm_num [W,B])
  intro Q hp hf
  have wt : (∏ p∈Q,W p) ≤ ∏ p∈Q,B p := Finset.prod_le_prod (fun p hh => by
    have h₁ := (wf (hp p hh).two_le).1
    have h₂ : (0:ℚ)≤1/(p:ℚ) := by positivity
    linarith) (fun p hh => (wf (hp p hh).two_le).2)
  exact (wt.trans (zleaf_bound (z:=5) (by decide) 7 (by decide) Q hf)).trans (by norm_num)

theorem thirteen_source {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*∏ p ∈ P,(p+1) = 2^(a+1)*5^e*∏ p ∈ P,p)
    (ha : 10 ≤ a) (he : 5 ≤ e) (large3 : ∀ p∈P, 3∣p+1 → 7905≤p) : ∃ p∈P,13∣p+1 ∧ p<1001 := by
  classical
  by_contra! h13
  have hpos (p : ℕ) (hp : p∈P) : 0<W p := by
    have := (wf (hP p hp).1.two_le).1
    have hu : (0:ℚ)≤1/(p:ℚ) := by positivity
    linarith
  obtain ⟨L,hLP,hl,hm⟩ := master_gen hP (hK5 e) (by positivity) E W
      (fun p hp => wf (hP p hp).1.two_le) (fun p hp c hc hd least hsp => by
        by_cases d3 : 3∣p+1
        · have cle := least 3 (by decide) (by decide) (by decide) d3
          have c2 := (hP c hc).1.two_le
          have cn := (hP c hc).2
          have ce : c=3 := by omega
          subst c
          have hab := (wf (hP p hp).1.two_le).2.trans (B_anti (by decide : 2≤7905) (large3 p hp d3))
          exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/3)).trans (by norm_num [W,B])
        · exact step (hP p hp).1 d3 (h13 p hp) hd hsp)
  let M := L.filter (fun p => ∃ k, p+1=2^k)
  let Z := L.filter (fun p => ¬ ∃ k, p+1=2^k)
  have hmP (p : ℕ) (hh : p∈M) := hLP (Finset.mem_filter.mp hh).1
  have hzP (p : ℕ) (hh : p∈Z) := hLP (Finset.mem_filter.mp hh).1
  have hM := mersenne_bound W M (fun p hh => (hP p (hmP p hh)).1)
    (fun p hh => (Finset.mem_filter.mp hh).2)
    (fun p hh => ⟨hpos p (hmP p hh),(wf (hP p (hmP p hh)).1.two_le).2⟩) (by norm_num [W,B])
  have hZ := smooth Z (fun p hh => (hP p (hzP p hh)).1) (fun p hh =>
    zleaf_form (by decide) (by decide) (hP p (hzP p hh)).1 (hP p (hzP p hh)).2
      (hl p (Finset.mem_filter.mp hh).1) (Finset.mem_filter.mp hh).2)
  have hfull := mul_le_mul hM hZ
    (Finset.prod_nonneg fun p hh => (hpos p (hzP p hh)).le) (by norm_num [W,B])
  change (∏ p ∈ L with ∃ k, p+1=2^k, W p) * (∏ p ∈ L with ¬ ∃ k,p+1=2^k, W p) ≤ _ at hfull
  rw [Finset.prod_filter_mul_prod_filter_not] at hfull
  have hpow2 := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) ha
  have hpow5 := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤5) he
  have ht : (1:ℚ)+1/2^a ≤ 1025/1024 := by
    have := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<2^10) hpow2
    norm_num [one_div] at this ⊢
    linarith only [this]
  have hs : ((1+5^e:ℕ):ℚ)/(5^e:ℕ) ≤ 3126/3125 := by
    push_cast
    rw [div_le_iff₀ (by positivity)]
    norm_num at hpow5
    linarith
  have z := hm.trans (mul_le_mul (mul_le_mul ht hs (by positivity) (by norm_num)) hfull
    (Finset.prod_nonneg fun p hh => (hpos p (hLP hh)).le) (by norm_num))
  norm_num [W,B] at z


theorem small_three {a e : ℕ} {P : Finset ℕ} (hP : ∀p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+5^e)*∏p∈P,(p+1)=2^(a+1)*5^e*∏p∈P,p)
    (ha : 10≤a) (he : 5≤e) (ev : e%4=2) :
    ∃q∈P, 3∣q+1 ∧ q≤7904 := by
  by_contra! h
  have h13 : 13∣1+5^e := (by decide : 13∣1+5^2).trans
    (one_add_pow_dvd_of_odd_mul (z:=5) (e0:=2) ev)
  obtain ⟨_,_,_,_,_,_,_,used⟩ := facts hP (hK5 e) E
  obtain ⟨p,hp,hd,_⟩ := thirteen_source hP E ha he h
  exact used 13 (by decide) (by decide) (by decide) h13 p hp hd

end EvenMarkedThirteen

/- The sole-repeated-five family with five-exponent two modulo four
has two-exponent two modulo four once the latter is at least ten.
The low two-adic class exclusions used here were established by adammcarter. -/
namespace EvenMarkedThirteen
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

private theorem big_binary {a q : ℕ} (hq : q.Prime) (hq2 : q≠2) (hqsmall : q≤7904)
    (ha : 4096∣a) : ¬q∣2^a+1 := by
  let : Fact q.Prime := ⟨hq⟩
  intro hd
  have nz : (2:ZMod q)≠0 := by
    intro z
    have div := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using z)
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp div)
  have hn := (ZMod.natCast_eq_zero_iff _ q).mpr hd
  push_cast at hn
  have power : (2:ZMod q)^a = -1 := eq_neg_of_add_eq_zero_left hn
  obtain ⟨k,u,ou,qu⟩ := Nat.exists_eq_two_pow_mul_odd (show q-1≠0 by have := hq.two_le; omega)
  have d := Nat.le_of_dvd (show 0<q-1 by have := hq.two_le; omega) (show 2^k∣q-1 from ⟨u,qu⟩)
  have small : k≤12 := by
    by_contra! big
    have z := Nat.pow_le_pow_right (by decide : 0<2) (show 13≤k by omega)
    norm_num at z
    omega
  have pda : 2^k∣a := (pow_dvd_pow 2 small).trans ha
  obtain ⟨v,av⟩ := pda
  have eq : a*u=(q-1)*v := by rw [av,qu]; ac_rfl
  have hz := calc
    (-1:ZMod q) = (-1:ZMod q)^u := ou.neg_one_pow.symm
    _ = (2:ZMod q)^(a*u) := by rw [pow_mul,power]
    _ = 1 := by rw [eq,pow_mul,ZMod.pow_card_sub_one_eq_one nz,one_pow]
  apply nz
  linear_combination -hz

private theorem binary_supplier {a e p : ℕ} {P : Finset ℕ} (hP : ∀r∈P,r.Prime ∧ r≠2)
    (E : (2^a+1)*(1+5^e)*∏r∈P,(r+1)=2^(a+1)*5^e*∏r∈P,r)
    (ha : 4∣a) (apos : 0<a) (hp : p∈P) (pd : 3∣p+1) : p∣2^a+1 := by
  obtain ⟨k,ak⟩ := ha
  have h3 : 2^a ≡ 1 [MOD 3] := by
    rw [ak,pow_mul]; simpa only [one_pow] using (show 2^4 ≡ 1 [MOD 3] by decide).pow k
  have h5 : 2^a ≡ 1 [MOD 5] := by
    rw [ak,pow_mul]; simpa only [one_pow] using (show 2^4 ≡ 1 [MOD 5] by decide).pow k
  change 2^a%3=1 at h3
  change 2^a%5=1 at h5
  obtain ⟨r,rpr,rd,rm⟩ := exists_prime_mod3 (2^a+1) (by omega)
  have ev : 2∣2^a := dvd_pow_self 2 apos.ne'
  have r2 : r≠2 := by rintro rfl; omega
  have r5 : r≠5 := by rintro rfl; omega
  obtain ⟨_,aRoot,unique,_,_,_,_,_⟩ := facts hP (hK5 e) E
  have rP := aRoot r rpr r2 (by simpa using r5) rd
  have eq := unique 3 (by decide) (by decide) (by decide) p hp r rP pd (by omega)
  exact eq ▸ rd

private theorem double_dvd {a d : ℕ} (hd : 0<d) (da : d∣a)
    (hm : a%(d+d)≠d) : (d+d)∣a := by
  obtain ⟨u,rfl⟩ := da
  rcases Nat.even_or_odd u with ⟨v,hv⟩|⟨v,hv⟩
  · exact ⟨v,by rw [hv]; ring⟩
  · exfalso
    apply hm
    rw [hv,show d*(2*v+1) = d+(d+d)*v by ring,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]

theorem two_mod_four {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (he : 5≤n.factorization 5) (ev : n.factorization 5%4=2) (ha : 10≤padicValNat 2 n) :
    padicValNat 2 n%4=2 := by
  obtain ⟨hP,_,E⟩ := setup hn hs
  obtain ⟨q,qP,qd,ql⟩ := small_three hP E ha he ev
  have neOdd : ¬ padicValNat 2 n%2=1 := by
    intro odd
    have sup := three_dvd_two_pow_add_one (m:=padicValNat 2 n) odd
    obtain ⟨_,_,_,used,_,_,_,_⟩ := facts hP (hK5 (n.factorization 5)) E
    exact used 3 (by decide) (by decide) (by decide) sup q qP qd
  by_contra! notTwo
  have four : 4∣padicValNat 2 n := by omega
  have bd := binary_supplier hP E four (by omega) qP qd
  obtain ⟨_,_,_,_,_,_,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,_⟩ :=
    H2_two_adic_classes hn (by decide : Nat.Prime 5) (by decide) (by decide) hs
  have h2 := c2 (by decide)
  have h3 := c3 (by decide) (by decide) (by decide)
  have h11 := c11 (by decide)
  have d8 : 8∣padicValNat 2 n := double_dvd (by decide) four h2
  have d16 : 16∣padicValNat 2 n := double_dvd (by decide) d8 h3
  have d32 : 32∣padicValNat 2 n := double_dvd (by decide) d16 c4
  have d64 : 64∣padicValNat 2 n := double_dvd (by decide) d32 c5
  have d128 : 128∣padicValNat 2 n := double_dvd (by decide) d64 c6
  have d256 : 256∣padicValNat 2 n := double_dvd (by decide) d128 c7
  have d512 : 512∣padicValNat 2 n := double_dvd (by decide) d256 c8
  have d1024 : 1024∣padicValNat 2 n := double_dvd (by decide) d512 c9
  have d2048 : 2048∣padicValNat 2 n := double_dvd (by decide) d1024 c10
  have d4096 : 4096∣padicValNat 2 n := double_dvd (by decide) d2048 h11
  exact big_binary (hP q qP).1 (hP q qP).2 ql d4096 bd

end EvenMarkedThirteen

/- The five small odd exponents of two are excluded directly by squarefreeness. -/

namespace SpentThreeAnchor
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

/-- Odd exponents of 2 below 10 never occur, for any exponent of 5. -/
theorem odd_two_at_least_eleven {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*∏ p ∈ P,(p+1) = 2^(a+1)*5^e*∏ p ∈ P,p)
    (ha : Odd a) : 11 ≤ a := by
  classical
  by_contra! small
  have odda := Nat.odd_iff.mp ha
  obtain ⟨follows,from2,_,used,_,_,_,_⟩ := facts hP (hK5 e) E
  have h3 := three_dvd_two_pow_add_one odda
  have h3P := from2 3 (by decide) (by decide) (by decide) h3
  have none3 := used 3 (by decide) (by decide) (by decide) h3
  have reject9 (h9 : 3*3∣2^a+1) : False :=
    S_sq hP (hK5 e) E Nat.prime_three (by decide) (by decide)
      ((h9.mul_right _).mul_right _)
  obtain h|h|h|h|h : a = 1 ∨ a = 3 ∨ a = 5 ∨ a = 7 ∨ a = 9 := by omega
  · subst a
    have h4 : 4 ∣ ∏ p ∈ P, (p+1) := Finset.dvd_prod_of_mem (fun p : ℕ => p+1) h3P
    obtain ⟨k,hk⟩ := (show Odd (5^e) from (by decide : Odd 5).pow)
    have h2 : 2 ∣ 1+5^e := ⟨k+1, by omega⟩
    have h8 : 8 ∣ (2^1+1)*(1+5^e)*∏ p∈P,(p+1) := by
      rw [Nat.mul_assoc]
      exact (mul_dvd_mul h2 h4).mul_left _
    rw [E] at h8
    have h8' : 4*2 ∣ 4*(5^e*∏p∈P,p) := by norm_num [Nat.mul_assoc] at h8 ⊢; exact h8
    have hprod := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<4) h8'
    rcases Nat.prime_two.dvd_mul.mp hprod with h5 | hcomp
    · exact (by decide : ¬2∣5) (Nat.prime_two.dvd_of_dvd_pow h5)
    · obtain ⟨p,hp,hd⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp hcomp
      exact (hP p hp).2 (((hP p hp).1.eq_one_or_self_of_dvd 2 hd).resolve_left (by decide)).symm
  · subst a
    exact reject9 (by decide)
  · subst a
    exact none3 11 (from2 11 (by decide) (by decide) (by decide) (by decide)) (by decide)
  · subst a
    have h43 := from2 43 (by decide) (by decide) (by decide) (by decide)
    exact none3 11 (follows 11 (by decide) (by decide) (by decide) 43 h43 (by decide)) (by decide)
  · subst a
    exact reject9 (by decide)


end SpentThreeAnchor

/- Complete the small-exponent cases for the even-five Graham estimate. -/
namespace EvenMarkedThirteen
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

theorem all_two_mod_four {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (he : 2<n.factorization 5)
    (ev : n.factorization 5%4=2) : padicValNat 2 n%4=2 := by
  let a := padicValNat 2 n
  by_cases hi : 10≤a
  · exact two_mod_four hn hs (by omega) ev hi
  obtain ⟨hP,_,E⟩ := setup hn hs
  have even : a%2=0 := by
    by_contra h
    have := SpentThreeAnchor.odd_two_at_least_eleven hP E (Nat.odd_iff.mpr (show a%2=1 by omega))
    change 11≤a at this
    omega
  have pos : 0<a := by
    simpa [a,Nat.factorization_def _ Nat.prime_two] using
      Nat.prime_two.factorization_pos_of_dvd hn.2.ne' (two_dvd_of_isUnitaryPerfect hn)
  obtain ⟨_,_,_,_,_,_,v2,v3,_⟩ := H2_two_adic_classes hn (by decide : Nat.Prime 5) (by decide) (by decide) hs
  have not4 : a%8≠4 := v2 (by decide)
  have not8 : a%16≠8 := v3 (by decide) (by decide) (by decide)
  change a%4=2
  omega

end EvenMarkedThirteen

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R3.H1 := by
  intro n hn hs he ev
  exact EvenMarkedThirteen.all_two_mod_four hn hs he ev
