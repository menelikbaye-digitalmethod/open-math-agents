import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R3_H2_R1

/-! Suppliers of three when five is the only repeated odd prime.

Suppose e, the exponent of five, is two modulo four. For a unitary perfect
number with e greater than two, one of five
listed primes (11, 23, 29, 47 or 59) q divides the number and supplies its single factor of three
through q+1. This q in turn comes from a larger simple prime r with
r+1=(6j+4)q. The results include a modulo-four restriction on the binary
exponent and a modulo-eight restriction on its odd divisors.

The path bounds are based on Graham and Adam M. Carter. The modulo-eight
identity is due to RGerhardt-Pressmind, building on aroth01, DPS0340 and
npnelson. The even-seed residue argument uses the registered work of
PianothShaveck and adammcarter. MacChan1203 independently described the
exponent-congruence route in event notes 237022 and 237744. The quantitative
supplier cutoff and the checked finite list are given explicitly here.
https://github.com/lefttosolve2/open-math-agents/pull/44002
https://doi.org/10.1080/00150517.1989.12429544
-/

namespace OddFiveSupply
abbrev balance (a e : ℕ) (P : Finset ℕ) : Prop :=
  (2^a+1)*(1+5^e)*∏ p ∈ P,(p+1) = 2^(a+1)*5^e*∏ p ∈ P,p
end OddFiveSupply

namespace OddFiveFamily
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main
lemma odd_index_mod_eight{a : ℕ} (hm : a%4=2)
    (seed : ∀ p, p.Prime → p ∣ 2^a+1 → p%3=2 → p=5) {d : ℕ}
    (hda : d ∣ a) (ho : d%2=1) : d%8=1 ∨ d%8=3 := by
  by_contra hgood
  have h8 : d%8=5 ∨ d%8=7 := by omega
  have hdiv : 2^(2*d)+1 ∣ 2^a+1 := by
    rw [Nat.add_comm (2^_), Nat.add_comm (2^a)]
    exact one_add_pow_dvd_of_odd_mul (mod_of_dvd_two_mod_four hda ho hm)
  have two3 (i : ℕ) : 2^i%3 = if i%2=0 then 1 else 2 := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ]; split_ifs at ih ⊢ <;> omega
  have two5 (i : ℕ) : 2^i%5 = match i%4 with | 0 => 1 | 1 => 2 | 2 => 4 | _ => 3 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ,Nat.mul_mod,ih]
      rcases (show i%4=0 ∨ i%4=1 ∨ i%4=2 ∨ i%4=3 by omega) with hi|hi|hi|hi <;>
        simp [hi,Nat.add_mod]
  set k := d/2
  have hdk : d=2*k+1 := by omega
  set L := 2^(2*k+1)+1-2^(k+1)
  set M := 2^(2*k+1)+1+2^(k+1)
  have hle : 2^(k+1) ≤ 2^(2*k+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hLM : L*M=2^(2*d)+1 := by
    dsimp [L,M]
    rw [hdk]
    zify [show 2^(k+1) ≤ 2^(2*k+1)+1 by omega]
    have hsquare : ((2:ℤ)^(k+1))^2=2*(2:ℤ)^(2*k+1) := by
      rw [←pow_mul,←pow_succ']; congr 1; omega
    have hdouble : (2:ℤ)^(2*(2*k+1))=((2:ℤ)^(2*k+1))^2 := by rw [mul_comm,pow_mul]
    linarith [hsquare,hdouble]
  have hm3d : 2^(2*k+1)%3=2 := by rw [two3]; simp
  have hbad (x : ℕ) (hx : x ∣ 2^(2*d)+1) (hx3 : x%3=2) (hx5 : ¬5 ∣ x) : False := by
    obtain ⟨p,hp,hpx,hp3⟩ := exists_prime_mod3 x hx3
    exact hx5 (seed p hp (hpx.trans (hx.trans hdiv)) hp3 ▸ hpx)
  rcases h8 with h8 | h8
  · have h3k : 2^(k+1)%3=2 := by rw [two3]; split_ifs <;> omega
    have h5d : 2^(2*k+1)%5=2 := by rw [two5, show (2*k+1)%4=1 by omega]; rfl
    have h5k : 2^(k+1)%5=3 := by rw [two5, show (k+1)%4=3 by omega]; rfl
    apply hbad M (hLM ▸ dvd_mul_left M L) <;> omega
  · have h3k : 2^(k+1)%3=1 := by rw [two3]; split_ifs <;> omega
    have h5d : 2^(2*k+1)%5=3 := by rw [two5, show (2*k+1)%4=3 by omega]; rfl
    have h5k : 2^(k+1)%5=1 := by rw [two5, show (k+1)%4=0 by omega]; rfl
    apply hbad L (hLM ▸ dvd_mul_right L M) <;> omega
end OddFiveFamily

/- A bounded supplier of 3 when the five-component consumes 13. The marked
weight at 3 increases the Graham bound by 7906/7904. The geometric-tail and
Graham path estimates are due to adammcarter. -/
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
      · simp only [Finset.mem_insert,Finset.mem_singleton] at hh
        rcases hh with rfl <;> norm_num [W,B]
      · have hab := (wf hp.two_le).2.trans (B_anti (by decide : 2≤97) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/7)).trans (by norm_num [W,B])
    · have hab := (wf hp.two_le).2.trans (B_anti (by decide : 2≤1001) (h13 hd))
      exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/13)).trans (by norm_num [W,B])
    · rcases lw (q:=151) {37} (by decide) hp hd h3 (by intro k; fin_cases k <;> norm_num) with hh | hh
      · simp only [Finset.mem_insert,Finset.mem_singleton] at hh
        rcases hh with rfl <;> norm_num [W,B]
      · have hab := (wf hp.two_le).2.trans (B_anti (by decide : 2≤151) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/19)).trans (by norm_num [W,B])
    · rcases lw (q:=433) {61} (by decide) hp hd h3 (by intro k; fin_cases k <;> norm_num) with hh | hh
      · simp only [Finset.mem_insert,Finset.mem_singleton] at hh
        rcases hh with rfl <;> norm_num [W,B]
      · have hab := (wf hp.two_le).2.trans (B_anti (by decide : 2≤433) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/31)).trans (by norm_num [W,B])
    · rcases lw (q:=739) {73} (by decide) hp hd h3 (by intro k; fin_cases k <;> norm_num) with hh | hh
      · simp only [Finset.mem_insert,Finset.mem_singleton] at hh
        rcases hh with rfl <;> norm_num [W,B]
      · have hab := (wf hp.two_le).2.trans (B_anti (by decide : 2≤739) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/37)).trans (by norm_num [W,B])
    · rcases lw (q:=853) {487} (by decide) hp hd h3 (by intro k; fin_cases k <;> norm_num) with hh | hh
      · simp only [Finset.mem_insert,Finset.mem_singleton] at hh
        rcases hh with rfl <;> norm_num [W,B]
      · have hab := (wf hp.two_le).2.trans (B_anti (by decide : 2≤853) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/61)).trans (by norm_num [W,B])
    · rcases lw (q:=1021) ∅ (by decide) hp hd h3 (by intro k; fin_cases k <;> norm_num) with hh | hh
      · exact (Finset.notMem_empty p hh).elim
      · have hab := (wf hp.two_le).2.trans (B_anti (by decide : 2≤1021) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/73)).trans (by norm_num [W,B])
    · rcases lw (q:=631) {157} (by decide) hp hd h3 (by intro k; fin_cases k <;> norm_num) with hh | hh
      · simp only [Finset.mem_insert,Finset.mem_singleton] at hh
        rcases hh with rfl <;> norm_num [W,B]
      · have hab := (wf hp.two_le).2.trans (B_anti (by decide : 2≤631) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/79)).trans (by norm_num [W,B])
    · rcases lw (q:=1777) ∅ (by decide) hp hd h3 (by intro k; fin_cases k <;> norm_num) with hh | hh
      · exact (Finset.notMem_empty p hh).elim
      · have hab := (wf hp.two_le).2.trans (B_anti (by decide : 2≤1777) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/127)).trans (by norm_num [W,B])
    · rcases lw (q:=5023) {313} (by decide) hp hd h3 (by intro k; fin_cases k <;> norm_num) with hh | hh
      · simp only [Finset.mem_insert,Finset.mem_singleton] at hh
        rcases hh with rfl <;> norm_num [W,B]
      · have hab := (wf hp.two_le).2.trans (B_anti (by decide : 2≤5023) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/157)).trans (by norm_num [W,B])
    · rcases lw (q:=6367) {397} (by decide) hp hd h3 (by intro k; fin_cases k <;> norm_num) with hh | hh
      · simp only [Finset.mem_insert,Finset.mem_singleton] at hh
        rcases hh with rfl <;> norm_num [W,B]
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

/- The binary seed has no simple prime equal to two modulo three. Its
only such factor is 5. The five seed has none after removing its factor 2. -/
namespace EvenMarkedThirteen
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

private theorem pow_period {b k m : ℕ} (h : b^k ≡ 1 [MOD m]) (a : ℕ) :
    b^a ≡ b^(a%k) [MOD m] := by
  calc
    _ = b^(a%k)*(b^k)^(a/k) := by rw [← pow_mul,← pow_add,Nat.mod_add_div]
    _ ≡ b^(a%k)*1^(a/k) [MOD m] := (Nat.ModEq.refl _).mul (h.pow _)
    _ = _ := by simp

private theorem no_five {a e : ℕ} {P : Finset ℕ} (hP : ∀p∈P,p.Prime ∧ p≠2)
    (E : OddFiveSupply.balance a e P) (hm : a%4=2) (ev : e%4=2) : ¬5∣a := by
  intro five
  have lift := one_add_pow_dvd_of_odd_mul (z:=2) (e0:=10) (e:=a) (by omega)
  have d41 : 41∣2^a+1 := (by decide : 41∣1+2^10).trans (by simpa [Nat.add_comm] using lift)
  have d13 : 13∣1+5^e := (by decide : 13∣1+5^2).trans (one_add_pow_dvd_of_odd_mul ev)
  obtain ⟨_,A,uniq,_,_,_,K,_⟩ := facts hP (hK5 e) E
  have p41 := A 41 (by decide) (by decide) (by decide) d41
  have p13 := K 13 (by decide) (by decide) (by decide) d13
  exact (by decide : 41≠13) (uniq 7 (by decide) (by decide) (by decide) 41 p41 13 p13 (by decide) (by decide))

private theorem no_bad {N : ℕ} (hm : N%3=1)
    (sq : ∀p, p.Prime → p%3=2 → p∣N → ¬p*p∣N)
    (unique : ∀p, p.Prime → p%3=2 → p∣N → ∀r, r.Prime → r%3=2 → r∣N → p=r)
    {p : ℕ} (pr : p.Prime) (pm : p%3=2) : ¬p∣N := by
  intro h
  obtain ⟨t,ht⟩ := h
  have dt : t∣N := ht ▸ dvd_mul_left t p
  have tm : t%3=2 := by rw [ht,Nat.mul_mod,pm] at hm; omega
  obtain ⟨r,rp,rt,rm⟩ := exists_prime_mod3 _ tm
  have dp : p∣N := ⟨t,ht⟩
  have eq := unique p pr pm dp r rp rm (rt.trans dt)
  subst r
  exact sq p pr pm dp (ht ▸ Nat.mul_dvd_mul_left p rt)

private theorem no_bad_block {a e N : ℕ} {P : Finset ℕ} (hP : ∀p∈P,p.Prime ∧ p≠2)
    (E : OddFiveSupply.balance a e P) (hm : N%3=1)
    (no2 : ¬2∣N) (no5 : ¬5∣N)
    (inc : ∀p, p.Prime → p≠2 → p≠5 → p∣N → p∈P)
    (sq : ∀p, p.Prime → p≠2 → p≠5 → p*p∣N → False)
    {p : ℕ} (pr : p.Prime) (pm : p%3=2) : ¬p∣N := by
  obtain ⟨_,_,uniq,_,_,_,_,_⟩ := facts hP (hK5 e) E
  have non (r : ℕ) (d : r∣N) : r≠2 ∧ r≠5 := ⟨fun h => no2 (h ▸ d),fun h => no5 (h ▸ d)⟩
  apply no_bad hm _ _ pr pm
  · exact fun r rp _ rd => sq r rp (non r rd).1 (non r rd).2
  · intro x xp xm xd y yp ym yd
    exact uniq 3 (by decide) (by decide) (by decide)
      x (inc x xp (non x xd).1 (non x xd).2 xd)
      y (inc y yp (non y yd).1 (non y yd).2 yd) (by omega) (by omega)

theorem binary_bad {a e : ℕ} {P : Finset ℕ} (hP : ∀p∈P,p.Prime ∧ p≠2)
    (E : OddFiveSupply.balance a e P) (hm : a%4=2) (ev : e%4=2)
    {p : ℕ} (pr : p.Prime) (pd : p∣2^a+1) (pm : p%3=2) : p=5 := by
  have a5 := no_five hP E hm ev
  have h3 := pow_period (show (2:ℕ)^2 ≡ 1 [MOD 3] by decide) a
  rw [show a%2=0 by omega,pow_zero] at h3
  change 2^a%3=1 at h3
  have h5 := pow_period (show (2:ℕ)^4 ≡ 1 [MOD 5] by decide) a
  rw [hm] at h5
  change 2^a%5=4 at h5
  have h25 := pow_period (show (2:ℕ)^20 ≡ 1 [MOD 25] by decide) a
  have unsq : ¬25∣2^a+1 := by
    change 2^a%25 = 2^(a%20)%25 at h25
    have cs : a%20=2 ∨ a%20=6 ∨ a%20=14 ∨ a%20=18 := by omega
    rcases cs with h|h|h|h <;> rw [h] at h25 <;> norm_num at h25 <;> omega
  obtain ⟨N,hN⟩ := (show 5∣2^a+1 by omega)
  have no2 : ¬2∣N := by
    have tw := dvd_pow_self 2 (show a≠0 by omega)
    omega
  have no5 : ¬5∣N := by
    rintro ⟨w,hw⟩
    exact unsq ⟨w,by rw [hN,hw]; ring⟩
  have nm : N%3=1 := by omega
  have dN : N∣2^a+1 := hN ▸ dvd_mul_left N 5
  obtain ⟨_,A,_,_,sq,_,_,_⟩ := facts hP (hK5 e) E
  by_contra pn
  have pN : p∣N := (pr.dvd_mul.mp (hN ▸ pd)).resolve_left
    (fun d => pn ((Nat.prime_dvd_prime_iff_eq pr (by decide)).mp d))
  exact no_bad_block hP E nm no2 no5 (fun r rp r2 r5 rd => A r rp r2 (by simpa using r5) (rd.trans dN))
    (fun r rp r2 r5 rs => sq r rp r2 (by simpa using r5) (rs.trans dN)) pr pm pN

theorem all_indices {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (he : 5≤n.factorization 5) (ev : n.factorization 5%4=2) (ha : 10≤padicValNat 2 n)
    {d : ℕ} (da : d∣padicValNat 2 n) (odd : Odd d) : d%8=1 ∨ d%8=3 := by
  obtain ⟨hP,_,E⟩ := setup hn hs
  have hm := two_mod_four hn hs he ev ha
  exact OddFiveFamily.odd_index_mod_eight hm (fun _ => binary_bad hP E hm ev) da (Nat.odd_iff.mp odd)


/-- The even five-seed residue lemma is due to adammcarter (H3.R1.H2.R1). -/
private theorem five_seed_residue {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ e * ∏ p ∈ P, p)
    (hev : Even e) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : p ∣ 1 + 5 ^ e) : p % 3 = 1 := by
  obtain ⟨j, hj⟩ := hev
  have hmod : 5 ^ e ≡ 1 [MOD 12] := by
    rw [hj, ← two_mul, pow_mul]
    simpa using (show 5 ^ 2 ≡ 1 [MOD 12] by decide).pow j
  change 5 ^ e % 12 = 1 at hmod
  let u := (1 + 5 ^ e) / 2
  have hU : 1 + 5 ^ e = 2 * u := by dsimp [u]; omega
  have hu6 : u % 6 = 1 := by dsimp [u]; omega
  rw [hU] at hd
  have hpu : p ∣ u := (hp.dvd_mul.mp hd).resolve_left
    (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
  obtain ⟨v, hv⟩ := hpu
  have hp3 : p % 3 ≠ 0 := by
    intro h0
    have := (Nat.dvd_of_mod_eq_zero h0).trans (show p ∣ u from ⟨v, hv⟩)
    omega
  by_contra hne
  have hpmod : p % 3 = 2 := by omega
  have hvmod : v % 3 = 2 := by
    have hrem : (p * v) % 3 = 1 := by rw [← hv]; omega
    rw [Nat.mul_mod, hpmod] at hrem
    omega
  obtain ⟨q, hq, hqv, hqmod⟩ := exists_prime_mod3 v hvmod
  have hqU : q ∣ u := hv ▸ (hqv.mul_left p)
  have hq2 : q ≠ 2 := by rintro rfl; omega
  have hn5 : ∀ r : ℕ, r ∣ 1 + 5 ^ e → r ≠ 5 := by
    intro r hr h5
    subst r
    have he0 : e ≠ 0 := by
      rintro rfl
      norm_num at hr
    have := (Nat.dvd_add_left (dvd_pow_self 5 he0)).mp hr
    omega
  have hpD : p ∣ 1 + 5 ^ e := hU ▸ hd
  have hqD : q ∣ 1 + 5 ^ e := hU ▸ hqU.mul_left 2
  have hp5 : p ∉ ({5} : Finset ℕ) := by simpa using hn5 p hpD
  have hq5 : q ∉ ({5} : Finset ℕ) := by simpa using hn5 q hqD
  obtain ⟨_, _, unique, _, _, _, member, _⟩ := facts hP (hK5 e) E
  have heq := unique 3 Nat.prime_three (by decide) (by decide)
    p (member p hp hp2 hp5 hpD) q (member q hq hq2 hq5 hqD) (by omega) (by omega)
  subst q
  have hs : p * p ∣ u := by rw [hv]; exact mul_dvd_mul_left p hqv
  have hsq : p * p ∣ 1 + 5 ^ e := hU ▸ hs.mul_left 2
  exact S_sq hP (hK5 e) E hp hp2 hp5 ((hsq.mul_left _).mul_right _)

set_option maxHeartbeats 1200000 in
theorem source_of_supplier {a e q : ℕ} {P : Finset ℕ} (hP : ∀p∈P,p.Prime ∧ p≠2)
    (h5 : 5∉P) (E : OddFiveSupply.balance a e P) (hm : a%4=2) (ev : e%4=2)
    (qP : q∈P) (qd : 3∣q+1) :
    ∃r∈P, (∃j : ℕ, r+1=(6*j+4)*q) ∧ q<r ∧
      ∀s∈P, q∣s+1 → s=r := by
  have q5 : q≠5 := fun h => h5 (h ▸ qP)
  have qpr := (hP q qP).1
  have q2 := (hP q qP).2
  have q3 : q%3=2 := by omega
  have nbin : ¬q∣2^a+1 := fun d => q5 (binary_bad hP E hm ev qpr d q3)
  have nfive : ¬q∣1+5^e := by
    intro d
    have z := five_seed_residue hP E (show Even e from ⟨e/2,by omega⟩) qpr q2 d
    omega
  have dd : q∣2^(a+1)*5^e*∏p∈P,p := (Finset.dvd_prod_of_mem id qP).mul_left _
  rw [←E] at dd
  rcases qpr.dvd_mul.mp dd with f|t
  · exact ((qpr.dvd_mul.mp f).elim nbin nfive).elim
  obtain ⟨r,rP,qr⟩ := (Prime.dvd_finsetProd_iff qpr.prime _).mp t
  obtain ⟨_,_,uniq,_,_,_,_,_⟩ := facts hP (hK5 e) E
  have qlt := qpr.two_le
  have qodd := Nat.odd_iff.mp (qpr.odd_of_ne_two q2)
  have nqr : q≠r := by
    rintro rfl
    have h : q∣1 := (Nat.dvd_add_right (dvd_refl q)).mp qr
    exact qpr.not_dvd_one h
  have r3 : ¬3∣r+1 := fun dr => nqr (uniq 3 (by decide) (by decide) (by decide) q qP r rP qd dr)
  have r3p : r≠3 := by
    rintro rfl
    have le := Nat.le_of_dvd (by decide : 0<3+1) qr
    omega
  have rd3 : ¬3∣r := fun d => r3p ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP r rP).1).mp d).symm
  have rmod : r%3=1 := by omega
  have ro := Nat.odd_iff.mp ((hP r rP).1.odd_of_ne_two (hP r rP).2)
  obtain ⟨k,hk⟩ := qr
  have k2 : k%2=0 := by
    have u := congrArg (·%2) hk
    rw [Nat.mul_mod,qodd] at u
    omega
  have k3 : k%3=1 := by
    have u := congrArg (·%3) hk
    rw [Nat.mul_mod,q3] at u
    omega
  have form : k=6*(k/6)+4 := by omega
  have lo := Nat.mul_le_mul_left q (show 4≤k by omega)
  refine ⟨r,rP,⟨k/6,by rw [hk,Nat.mul_comm q,←form]⟩,by omega,?_⟩
  intro s sP d
  exact uniq q qpr q2 (by simpa using q5) s sP r rP d ⟨k,hk⟩

end EvenMarkedThirteen

/- A bounded supplier of 3 when the five-component consumes 13. The marked
weight at 3 increases the Graham bound by 1293/1291. The geometric-tail and
Graham path estimates are due to adammcarter. -/
namespace EvenSaturated
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

private def B (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)
private def W (p : ℕ) : ℚ :=
  if p=3 then (4/3)*(848/845) else
  if p=7 then 16/13 else
  if p=13 then 14/13 else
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
    (h13 : ¬13∣p+1) (h7 : 7∣p+1 → p=13) (hd : c∣p+1) (hsp : W c≠B c) :
       (1+1/(c:ℚ))*W p ≤ W c := by
  by_cases hx : c∈({3,7,13,19,31,37,61,73,79,127,157,199,313,397,487} : Finset ℕ)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (h3 hd).elim
    · rw [h7 hd]; norm_num [W,B]
    · exact (h13 hd).elim
    · rcases lw (q:=151) {37} (by decide) hp hd h3 (by intro k; fin_cases k <;> norm_num) with hh | hh
      · simp only [Finset.mem_insert,Finset.mem_singleton] at hh
        rcases hh with rfl <;> norm_num [W,B]
      · have hab := (wf hp.two_le).2.trans (B_anti (by decide : 2≤151) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/19)).trans (by norm_num [W,B])
    · rcases lw (q:=433) {61} (by decide) hp hd h3 (by intro k; fin_cases k <;> norm_num) with hh | hh
      · simp only [Finset.mem_insert,Finset.mem_singleton] at hh
        rcases hh with rfl <;> norm_num [W,B]
      · have hab := (wf hp.two_le).2.trans (B_anti (by decide : 2≤433) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/31)).trans (by norm_num [W,B])
    · rcases lw (q:=739) {73} (by decide) hp hd h3 (by intro k; fin_cases k <;> norm_num) with hh | hh
      · simp only [Finset.mem_insert,Finset.mem_singleton] at hh
        rcases hh with rfl <;> norm_num [W,B]
      · have hab := (wf hp.two_le).2.trans (B_anti (by decide : 2≤739) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/37)).trans (by norm_num [W,B])
    · rcases lw (q:=853) {487} (by decide) hp hd h3 (by intro k; fin_cases k <;> norm_num) with hh | hh
      · simp only [Finset.mem_insert,Finset.mem_singleton] at hh
        rcases hh with rfl <;> norm_num [W,B]
      · have hab := (wf hp.two_le).2.trans (B_anti (by decide : 2≤853) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/61)).trans (by norm_num [W,B])
    · rcases lw (q:=1021) ∅ (by decide) hp hd h3 (by intro k; fin_cases k <;> norm_num) with hh | hh
      · exact (Finset.notMem_empty p hh).elim
      · have hab := (wf hp.two_le).2.trans (B_anti (by decide : 2≤1021) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/73)).trans (by norm_num [W,B])
    · rcases lw (q:=631) {157} (by decide) hp hd h3 (by intro k; fin_cases k <;> norm_num) with hh | hh
      · simp only [Finset.mem_insert,Finset.mem_singleton] at hh
        rcases hh with rfl <;> norm_num [W,B]
      · have hab := (wf hp.two_le).2.trans (B_anti (by decide : 2≤631) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/79)).trans (by norm_num [W,B])
    · rcases lw (q:=1777) ∅ (by decide) hp hd h3 (by intro k; fin_cases k <;> norm_num) with hh | hh
      · exact (Finset.notMem_empty p hh).elim
      · have hab := (wf hp.two_le).2.trans (B_anti (by decide : 2≤1777) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/127)).trans (by norm_num [W,B])
    · rcases lw (q:=5023) {313} (by decide) hp hd h3 (by intro k; fin_cases k <;> norm_num) with hh | hh
      · simp only [Finset.mem_insert,Finset.mem_singleton] at hh
        rcases hh with rfl <;> norm_num [W,B]
      · have hab := (wf hp.two_le).2.trans (B_anti (by decide : 2≤5023) hh)
        exact (mul_le_mul_of_nonneg_left hab (by norm_num : (0:ℚ)≤1+1/157)).trans (by norm_num [W,B])
    · rcases lw (q:=6367) {397} (by decide) hp hd h3 (by intro k; fin_cases k <;> norm_num) with hh | hh
      · simp only [Finset.mem_insert,Finset.mem_singleton] at hh
        rcases hh with rfl <;> norm_num [W,B]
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


private def G (p : ℕ) : ℚ := (2*(p:ℚ)+2)/(2*(p:ℚ)-1)
private def V (p : ℕ) : ℚ := if p%3=2 then G p else W p

private theorem g_bounds {p : ℕ} (hp : 2≤p) : 1+1/(p:ℚ)≤G p ∧ G p≤B p := by
  have hh : (2:ℚ)≤p := by exact_mod_cast hp
  unfold G B
  constructor
  · apply (le_div_iff₀ (by linarith)).mpr
    field_simp
    nlinarith
  · apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith

private theorem v_le {p : ℕ} (hp : 2≤p) : V p≤W p := by
  by_cases h : p%3=2
  · rw [V,if_pos h]
    have hW : W p=B p := by
      simp [W,show p≠3 by omega, show p≠7 by omega, show p≠13 by omega, show p≠19 by omega, show p≠31 by omega, show p≠37 by omega, show p≠61 by omega, show p≠73 by omega, show p≠79 by omega, show p≠127 by omega, show p≠157 by omega, show p≠199 by omega, show p≠313 by omega, show p≠397 by omega, show p≠487 by omega]
    exact hW ▸ (g_bounds hp).2
  · simp [V,h]

private theorem vf {p : ℕ} (hp : 2≤p) : 1+1/(p:ℚ)≤V p ∧ V p≤B p := by
  by_cases h : p%3=2
  · simpa [V,h] using g_bounds hp
  · simpa [V,h] using wf hp

private theorem g_step {p c : ℕ} (pp : p.Prime) (op : p≠2) (cp : c.Prime) (oc : c≠2)
    (cm : c%3=2) (hd : c∣p+1) : (1+1/(c:ℚ))*V p≤G c := by
  obtain ⟨k,hk⟩ := hd
  have ce := cp.odd_of_ne_two oc
  have pe := pp.odd_of_ne_two op
  have co := Nat.odd_iff.mp ce
  have po := Nat.odd_iff.mp pe
  have cc := cp.two_le
  have cf : 5≤c := by omega
  have p3 : p≠3 := by
    rintro rfl
    have h := Nat.le_of_dvd (by decide : 0<3+1) (show c∣3+1 from ⟨k,hk⟩)
    omega
  have nd3 : ¬3∣p := fun x => p3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp x).symm
  have k4 : 4≤k := by
    by_contra! sm
    interval_cases k <;> simp_all <;> omega
  have low := Nat.mul_le_mul_left c k4
  have glo : 4*c-1≤p := by rw [Nat.mul_comm 4]; omega
  have bound := (vf pp.two_le).2.trans (B_anti (a:=4*c-1) (by omega) glo)
  apply (mul_le_mul_of_nonneg_left bound (by positivity)).trans
  have hc : (2:ℚ)≤c := by exact_mod_cast cc
  unfold G
  rw [Nat.cast_sub (by omega : 1≤4*c)]
  push_cast
  apply le_of_eq
  ring_nf
  field_simp [show (c:ℚ)≠0 by linarith,show -2+(c:ℚ)*4≠0 by linarith,show -1+(c:ℚ)*2≠0 by linarith] <;> ring

private theorem gamma_large {p : ℕ} (hp : 423≤p) : G p≤848/845 := by
  have h : (423:ℚ)≤p := by exact_mod_cast hp
  unfold G
  apply (div_le_div_iff₀ (by linarith) (by norm_num)).mpr
  linarith

theorem small_three {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*∏ p ∈ P,(p+1) = 2^(a+1)*5^e*∏ p ∈ P,p)
    (ha : 20 ≤ a) (he : 10 ≤ e) (ev : e%4=2) : ∃ p∈P,3∣p+1 ∧ p≤422 := by
  classical
  by_contra! large3
  have d13 : 13∣1+5^e := (by decide : 13∣1+5^2).trans (one_add_pow_dvd_of_odd_mul ev)
  obtain ⟨_,_,uniq,_,_,_,root,used⟩ := facts hP (hK5 e) E
  have c13 := root 13 (by decide) (by decide) (by decide) d13
  have h13 := used 13 (by decide) (by decide) (by decide) d13
  have h7 {p : ℕ} (hp : p∈P) (d : 7∣p+1) : p=13 :=
    uniq 7 (by decide) (by decide) (by decide) p hp 13 c13 d (by decide)
  have hpos (p : ℕ) (hp : p∈P) : 0<V p := by
    have := (vf (hP p hp).1.two_le).1
    have hu : (0:ℚ)≤1/(p:ℚ) := by positivity
    linarith
  obtain ⟨L,hLP,hl,hm⟩ := master_gen hP (hK5 e) (by positivity) E V
      (fun p hp => vf (hP p hp).1.two_le) (fun p hp c hc hd least hsp => by
        by_cases d3 : 3∣p+1
        · have cle := least 3 (by decide) (by decide) (by decide) d3
          have c2 := (hP c hc).1.two_le
          have cn := (hP c hc).2
          have ce : c=3 := by omega
          subst c
          have pm : p%3=2 := by omega
          rw [V,if_pos pm]
          exact (mul_le_mul_of_nonneg_left (gamma_large (large3 p hp d3))
            (by norm_num : (0:ℚ)≤1+1/3)).trans (by norm_num [V,W,B])
        · by_cases cb : c%3=2
          · rw [show V c=G c by simp [V,cb]]
            exact g_step (hP p hp).1 (hP p hp).2 (hP c hc).1 (hP c hc).2 cb hd
          · have cc : V c=W c := by simp [V,cb]
            rw [cc] at hsp ⊢
            exact (mul_le_mul_of_nonneg_left (v_le (hP p hp).1.two_le) (by positivity)).trans
              (step (hP p hp).1 d3 (h13 p hp) (h7 hp) hd hsp))
  let M := L.filter (fun p => ∃ k, p+1=2^k)
  let Z := L.filter (fun p => ¬ ∃ k, p+1=2^k)
  have hmP (p : ℕ) (hh : p∈M) := hLP (Finset.mem_filter.mp hh).1
  have hzP (p : ℕ) (hh : p∈Z) := hLP (Finset.mem_filter.mp hh).1
  have hM := mersenne_bound V M (fun p hh => (hP p (hmP p hh)).1)
    (fun p hh => (Finset.mem_filter.mp hh).2)
    (fun p hh => ⟨hpos p (hmP p hh),(vf (hP p (hmP p hh)).1.two_le).2⟩) (by norm_num [V,W,B])
  have hZ := smooth Z (fun p hh => (hP p (hzP p hh)).1) (fun p hh =>
    zleaf_form (by decide) (by decide) (hP p (hzP p hh)).1 (hP p (hzP p hh)).2
      (hl p (Finset.mem_filter.mp hh).1) (Finset.mem_filter.mp hh).2)
  have hVW : (∏p∈Z,V p)≤∏p∈Z,W p := Finset.prod_le_prod
    (fun p hp => (hpos p (hzP p hp)).le) (fun p hp => v_le (hP p (hzP p hp)).1.two_le)
  have hfull := mul_le_mul hM (hVW.trans hZ)
    (Finset.prod_nonneg fun p hh => (hpos p (hzP p hh)).le) (by norm_num [V,W,B])
  change (∏ p ∈ L with ∃ k, p+1=2^k, V p) * (∏ p ∈ L with ¬ ∃ k,p+1=2^k, V p) ≤ _ at hfull
  rw [Finset.prod_filter_mul_prod_filter_not] at hfull
  have hpow2 := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) ha
  have hpow5 := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤5) he
  have ht : (1:ℚ)+1/2^a ≤ 1048577/1048576 := by
    have := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<2^20) hpow2
    norm_num [one_div] at this ⊢
    linarith only [this]
  have hs : ((1+5^e:ℕ):ℚ)/(5^e:ℕ) ≤ 9765626/9765625 := by
    push_cast
    rw [div_le_iff₀ (by positivity)]
    norm_num at hpow5
    linarith
  have z := hm.trans (mul_le_mul (mul_le_mul ht hs (by positivity) (by norm_num)) hfull
    (Finset.prod_nonneg fun p hh => (hpos p (hLP hh)).le) (by norm_num))
  norm_num [V,W,B] at z


end EvenSaturated

/- The saturated sources of 3, 7 and 13 restrict the possible suppliers of 3
when five is the only repeated odd prime and its exponent is two modulo four.
Each elimination follows prime factors of u+1 to a square or two incompatible
sources. The finite coverage and every factor and collision are checked below.
-/
namespace EvenFiveSuppliers
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

def feasible : List ℕ := [11,23,29,47,59,113,149,191,227,239,383,443,479,569,599,743,761,887]
private def excluded : List ℕ := [17,41,53,71,83,89,101,107,131,137,167,173,179,197,233,251,257,263,269,281,293,311,317,347,353,359,389,401,419,431,449,461,467,491,503,509,521,557,563,587,593,617,641,647,653,659,677,683,701,719,773,797,809,821,827,839,857,863,881]

set_option maxRecDepth 16000 in
private theorem covered : ∀ i : Fin 901, i.val.Prime → i.val≠2 → i.val≠5 →
    3∣i.val+1 → i.val∈feasible ∨ i.val∈excluded := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem filter_supplier {a e q : ℕ} {P : Finset ℕ} (hP : ∀p∈P, p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+5^e)*∏p∈P,(p+1)=2^(a+1)*5^e*∏p∈P,p)
    (ev : e%4=2) (hqP : q∈P) (n5 : q≠5) (q3 : 3∣q+1) (hbound : q≤900) : q∈feasible := by
  have d13 : 13∣1+5^e := (by decide : 13∣1+5^2).trans (one_add_pow_dvd_of_odd_mul (z:=5) (e0:=2) ev)
  obtain ⟨child,_,unique,_,_,square,root,used⟩ := facts hP (hK5 _) E
  have h13 := root 13 (by decide) (by decide) (by decide) d13
  have h7 := child 7 (by decide) (by decide) (by decide) 13 h13 (by decide)
  rcases covered ⟨q,by omega⟩ (hP q hqP).1 (hP q hqP).2 n5 q3 with yes | no
  · exact yes
  exfalso
  change q∈excluded at no
  simp only [excluded,List.mem_cons,List.not_mem_nil,or_false] at no
  rcases no with eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq
  · subst q
    exact square 3 (by norm_num) (by decide) (by decide) 17 hqP (by decide)
  · subst q
    exact (by decide : (41:ℕ)≠13) (unique 7 (by norm_num) (by decide) (by decide) 41 hqP 13 h13 (by decide) (by decide))
  · subst q
    exact square 3 (by norm_num) (by decide) (by decide) 53 hqP (by decide)
  · subst q
    exact square 3 (by norm_num) (by decide) (by decide) 71 hqP (by decide)
  · subst q
    exact (by decide : (83:ℕ)≠13) (unique 7 (by norm_num) (by decide) (by decide) 83 hqP 13 h13 (by decide) (by decide))
  · subst q
    exact square 3 (by norm_num) (by decide) (by decide) 89 hqP (by decide)
  · subst q
    have h17 := child 17 (by norm_num) (by decide) (by decide) 101 hqP (by decide)
    exact square 3 (by norm_num) (by decide) (by decide) 17 h17 (by decide)
  · subst q
    exact square 3 (by norm_num) (by decide) (by decide) 107 hqP (by decide)
  · subst q
    have h11 := child 11 (by norm_num) (by decide) (by decide) 131 hqP (by decide)
    exact (by decide : (11:ℕ)≠131) (unique 3 (by norm_num) (by decide) (by decide) 11 h11 131 hqP (by decide) (by decide))
  · subst q
    have h23 := child 23 (by norm_num) (by decide) (by decide) 137 hqP (by decide)
    exact (by decide : (23:ℕ)≠137) (unique 3 (by norm_num) (by decide) (by decide) 23 h23 137 hqP (by decide) (by decide))
  · subst q
    exact (by decide : (167:ℕ)≠13) (unique 7 (by norm_num) (by decide) (by decide) 167 hqP 13 h13 (by decide) (by decide))
  · subst q
    have h29 := child 29 (by norm_num) (by decide) (by decide) 173 hqP (by decide)
    exact (by decide : (29:ℕ)≠173) (unique 3 (by norm_num) (by decide) (by decide) 29 h29 173 hqP (by decide) (by decide))
  · subst q
    exact square 3 (by norm_num) (by decide) (by decide) 179 hqP (by decide)
  · subst q
    exact square 3 (by norm_num) (by decide) (by decide) 197 hqP (by decide)
  · subst q
    exact square 3 (by norm_num) (by decide) (by decide) 233 hqP (by decide)
  · subst q
    exact square 3 (by norm_num) (by decide) (by decide) 251 hqP (by decide)
  · subst q
    have h43 := child 43 (by norm_num) (by decide) (by decide) 257 hqP (by decide)
    have h11 := child 11 (by norm_num) (by decide) (by decide) 43 h43 (by decide)
    exact (by decide : (11:ℕ)≠257) (unique 3 (by norm_num) (by decide) (by decide) 11 h11 257 hqP (by decide) (by decide))
  · subst q
    have h11 := child 11 (by norm_num) (by decide) (by decide) 263 hqP (by decide)
    exact (by decide : (11:ℕ)≠263) (unique 3 (by norm_num) (by decide) (by decide) 11 h11 263 hqP (by decide) (by decide))
  · subst q
    exact square 3 (by norm_num) (by decide) (by decide) 269 hqP (by decide)
  · subst q
    have h47 := child 47 (by norm_num) (by decide) (by decide) 281 hqP (by decide)
    exact (by decide : (47:ℕ)≠281) (unique 3 (by norm_num) (by decide) (by decide) 47 h47 281 hqP (by decide) (by decide))
  · subst q
    exact square 7 (by norm_num) (by decide) (by decide) 293 hqP (by decide)
  · subst q
    exact used 13 (by decide) (by decide) (by decide) d13 311 hqP (by decide)
  · subst q
    have h53 := child 53 (by norm_num) (by decide) (by decide) 317 hqP (by decide)
    exact square 3 (by norm_num) (by decide) (by decide) 53 h53 (by decide)
  · subst q
    have h29 := child 29 (by norm_num) (by decide) (by decide) 347 hqP (by decide)
    exact (by decide : (29:ℕ)≠347) (unique 3 (by norm_num) (by decide) (by decide) 29 h29 347 hqP (by decide) (by decide))
  · subst q
    have h59 := child 59 (by norm_num) (by decide) (by decide) 353 hqP (by decide)
    exact (by decide : (59:ℕ)≠353) (unique 3 (by norm_num) (by decide) (by decide) 59 h59 353 hqP (by decide) (by decide))
  · subst q
    exact square 3 (by norm_num) (by decide) (by decide) 359 hqP (by decide)
  · subst q
    exact used 13 (by decide) (by decide) (by decide) d13 389 hqP (by decide)
  · subst q
    have h67 := child 67 (by norm_num) (by decide) (by decide) 401 hqP (by decide)
    have h17 := child 17 (by norm_num) (by decide) (by decide) 67 h67 (by decide)
    exact square 3 (by norm_num) (by decide) (by decide) 17 h17 (by decide)
  · subst q
    exact (by decide : (419:ℕ)≠13) (unique 7 (by norm_num) (by decide) (by decide) 419 hqP 13 h13 (by decide) (by decide))
  · subst q
    exact square 3 (by norm_num) (by decide) (by decide) 431 hqP (by decide)
  · subst q
    exact square 3 (by norm_num) (by decide) (by decide) 449 hqP (by decide)
  · subst q
    exact (by decide : (461:ℕ)≠13) (unique 7 (by norm_num) (by decide) (by decide) 461 hqP 13 h13 (by decide) (by decide))
  · subst q
    exact square 3 (by norm_num) (by decide) (by decide) 467 hqP (by decide)
  · subst q
    have h41 := child 41 (by norm_num) (by decide) (by decide) 491 hqP (by decide)
    exact (by decide : (41:ℕ)≠491) (unique 3 (by norm_num) (by decide) (by decide) 41 h41 491 hqP (by decide) (by decide))
  · subst q
    exact square 3 (by norm_num) (by decide) (by decide) 503 hqP (by decide)
  · subst q
    have h17 := child 17 (by norm_num) (by decide) (by decide) 509 hqP (by decide)
    exact square 3 (by norm_num) (by decide) (by decide) 17 h17 (by decide)
  · subst q
    exact square 3 (by norm_num) (by decide) (by decide) 521 hqP (by decide)
  · subst q
    exact square 3 (by norm_num) (by decide) (by decide) 557 hqP (by decide)
  · subst q
    have h47 := child 47 (by norm_num) (by decide) (by decide) 563 hqP (by decide)
    exact (by decide : (47:ℕ)≠563) (unique 3 (by norm_num) (by decide) (by decide) 47 h47 563 hqP (by decide) (by decide))
  · subst q
    exact square 7 (by norm_num) (by decide) (by decide) 587 hqP (by decide)
  · subst q
    exact square 3 (by norm_num) (by decide) (by decide) 593 hqP (by decide)
  · subst q
    have h103 := child 103 (by norm_num) (by decide) (by decide) 617 hqP (by decide)
    exact used 13 (by decide) (by decide) (by decide) d13 103 h103 (by decide)
  · subst q
    have h107 := child 107 (by norm_num) (by decide) (by decide) 641 hqP (by decide)
    exact square 3 (by norm_num) (by decide) (by decide) 107 h107 (by decide)
  · subst q
    exact square 3 (by norm_num) (by decide) (by decide) 647 hqP (by decide)
  · subst q
    have h109 := child 109 (by norm_num) (by decide) (by decide) 653 hqP (by decide)
    have h11 := child 11 (by norm_num) (by decide) (by decide) 109 h109 (by decide)
    exact (by decide : (11:ℕ)≠653) (unique 3 (by norm_num) (by decide) (by decide) 11 h11 653 hqP (by decide) (by decide))
  · subst q
    have h11 := child 11 (by norm_num) (by decide) (by decide) 659 hqP (by decide)
    exact (by decide : (11:ℕ)≠659) (unique 3 (by norm_num) (by decide) (by decide) 11 h11 659 hqP (by decide) (by decide))
  · subst q
    have h113 := child 113 (by norm_num) (by decide) (by decide) 677 hqP (by decide)
    exact (by decide : (113:ℕ)≠677) (unique 3 (by norm_num) (by decide) (by decide) 113 h113 677 hqP (by decide) (by decide))
  · subst q
    exact square 3 (by norm_num) (by decide) (by decide) 683 hqP (by decide)
  · subst q
    exact square 3 (by norm_num) (by decide) (by decide) 701 hqP (by decide)
  · subst q
    exact square 3 (by norm_num) (by decide) (by decide) 719 hqP (by decide)
  · subst q
    exact square 3 (by norm_num) (by decide) (by decide) 773 hqP (by decide)
  · subst q
    exact (by decide : (797:ℕ)≠13) (unique 7 (by norm_num) (by decide) (by decide) 797 hqP 13 h13 (by decide) (by decide))
  · subst q
    exact square 3 (by norm_num) (by decide) (by decide) 809 hqP (by decide)
  · subst q
    have h137 := child 137 (by norm_num) (by decide) (by decide) 821 hqP (by decide)
    exact (by decide : (137:ℕ)≠821) (unique 3 (by norm_num) (by decide) (by decide) 137 h137 821 hqP (by decide) (by decide))
  · subst q
    exact square 3 (by norm_num) (by decide) (by decide) 827 hqP (by decide)
  · subst q
    exact (by decide : (839:ℕ)≠13) (unique 7 (by norm_num) (by decide) (by decide) 839 hqP 13 h13 (by decide) (by decide))
  · subst q
    have h11 := child 11 (by norm_num) (by decide) (by decide) 857 hqP (by decide)
    exact used 13 (by decide) (by decide) (by decide) d13 857 hqP (by decide)
  · subst q
    exact square 3 (by norm_num) (by decide) (by decide) 863 hqP (by decide)
  · subst q
    exact square 3 (by norm_num) (by decide) (by decide) 881 hqP (by decide)

end EvenFiveSuppliers

/- Eleven candidates for the prime supplying three in the large even-exponent family. -/
namespace EvenFiveSuppliers
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

theorem eleven_suppliers {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (he : 10≤n.factorization 5) (ev : n.factorization 5%4=2) (ha : 20≤padicValNat 2 n) :
    ∃q r : ℕ, q∈([11,23,29,47,59,113,149,191,227,239,383] : List ℕ) ∧
      q.Prime ∧ q∣n ∧ 3∣q+1 ∧ r.Prime ∧ r∣n ∧ ∃j : ℕ, r+1=(6*j+4)*q := by
  obtain ⟨hP,h5,E⟩ := setup hn hs
  obtain ⟨q,hq,three,bound⟩ := EvenSaturated.small_three hP E ha he ev
  have part := filter_supplier hP E ev hq (fun e => h5 (e ▸ hq)) three (by omega)
  have chosen : q∈([11,23,29,47,59,113,149,191,227,239,383] : List ℕ) := by
    simp only [feasible,List.mem_cons,List.not_mem_nil,or_false] at part ⊢
    omega
  have hm := EvenMarkedThirteen.two_mod_four hn hs (by omega) ev (by omega)
  obtain ⟨r,hr,edge,_,_⟩ := EvenMarkedThirteen.source_of_supplier hP h5 E hm ev hq three
  have divides {x : ℕ} (hx : x∈(n.primeFactors.erase 2).filter (fun p => p∉({5}:Finset ℕ))) : x∣n :=
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hx).1)
  exact ⟨q,r,chosen,(hP q hq).1,divides hq,three,(hP r hr).1,divides hr,edge⟩

end EvenFiveSuppliers
/- A uniform correction for the one supplier of 3 when it is at least 149. -/
namespace EvenCapRules
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

theorem edge {a e q p : ℕ} {P : Finset ℕ} (hP : ∀r∈P,r.Prime ∧ r≠2)
    (h5 : 5∉P) (E : OddFiveSupply.balance a e P) (hm : a%4=2) (ev : e%4=2)
    (qP : q∈P) (qd : 3∣q+1) (hql : 149≤q) (pP : p∈P) (dp : q∣p+1) :
    (1+1/(q:ℚ))*(((p:ℚ)+1)/((p:ℚ)-1))≤125/124 := by
  obtain ⟨r,_,⟨j,hj⟩,_,unique⟩ := EvenMarkedThirteen.source_of_supplier hP h5 E hm ev qP qd
  have same := unique p pP dp
  subst r
  have low4 : 4*q≤p+1 := hj ▸ Nat.mul_le_mul_right q (show 4≤6*j+4 by omega)
  have qb : (149:ℚ)≤q := by exact_mod_cast hql
  by_cases large : 187≤q
  · have a1 := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<187) (show (187:ℚ)≤q by exact_mod_cast large)
    have b1 := B_anti (by decide : 2≤747) (show 747≤p by omega)
    calc
      _ ≤ (1 + 1/187)*(((747:ℚ)+1)/(747-1)) :=
        mul_le_mul (by linarith only [a1]) b1 (B_nonneg (hP p pP).1.one_lt.le) (by norm_num)
      _ ≤ _ := by norm_num
  have q3 : q%3=2 := by omega
  have qpr := (hP q qP).1
  have listed : q=149 ∨ q=167 ∨ q=173 ∨ q=179 := by
    have h : ∀i : Fin 38,(149+i.val).Prime → (149+i.val)%3=2 →
        149+i.val=149 ∨ 149+i.val=167 ∨ 149+i.val=173 ∨ 149+i.val=179 := by decide +kernel
    have z := h ⟨q-149,by omega⟩
    dsimp only at z
    rw [show 149+(q-149)=q by omega] at z
    exact z qpr q3
  have q173 : q≠173 := by
    rintro rfl
    obtain ⟨f,_,un,_,_,_,_,_⟩ := facts hP (hK5 e) E
    have x := f 29 (by decide) (by decide) (by decide) 173 qP (by decide)
    exact (by decide : 29≠173) (un 3 (by decide) (by decide) (by decide) 29 x 173 qP (by decide) qd)
  have jo : j≠0 := by
    rintro rfl
    have z : ¬(4*q-1).Prime := by
      rcases listed with h|h|h|h
      · rw [h]; norm_num
      · rw [h]; norm_num
      · exact (q173 h).elim
      · rw [h]; norm_num
    have ep : p=4*q-1 := by simp at hj; omega
    exact z (ep ▸ (hP p pP).1)
  have low10 : 10*q≤p+1 := hj ▸ Nat.mul_le_mul_right q (show 10≤6*j+4 by omega)
  have a1 := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<149) qb
  have b1 := B_anti (by decide : 2≤1489) (show 1489≤p by omega)
  calc
    _ ≤ (1 + 1/149)*(((1489:ℚ)+1)/(1489-1)) :=
      mul_le_mul (by linarith only [a1]) b1 (B_nonneg (hP p pP).1.one_lt.le) (by norm_num)
    _ ≤ _ := by norm_num

end EvenCapRules

/- A finite rational Graham weight table for even five-exponents. -/
namespace EvenCaseHigh
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main
private def B (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)
private def W (p : ℕ) : ℚ :=
  if p=3 then 125/93 else
  if p=7 then 16/13 else
  if p=13 then 14/13 else
  if p=19 then 70400/64173 else
  if p=31 then 5120/4869 else
  if p=37 then 66880/64173 else
  if p=61 then 4960/4869 else
  if p=73 then 65120/64173 else
  if p=79 then 10240/10011 else
  if p=127 then 22016/21831 else
  if p=157 then 10112/10011 else
  if p=199 then 6400/6351 else
  if p=313 then 10048/10011 else
  if p=397 then 6368/6351 else
  if p=487 then 4880/4869 else
  if p=499 then 8800/8769 else
  if p=997 then 43912/43845 else
  if p=1249 then 12500/12489 else
  if p=1279 then 20480/20451 else
  if p=1459 then 64240/64173 else
  if p=1993 then 43868/43845 else
  if p=1999 then 1600/1599 else
  if p=2503 then 10016/10011 else
  if p=2539 then 21844/21831 else
  if p=2557 then 20464/20451 else
  if p=2917 then 64196/64173 else
  if p=4999 then 4750/4749 else
  if p=5077 then 109177/109155 else
  if p=5113 then 20456/20451 else
  B p

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem wf {p : ℕ} (hp : 2≤p) : 1+1/(p:ℚ)≤W p ∧ W p≤B p := by
  by_cases hx : p∈({3,7,13,19,31,37,61,73,79,127,157,199,313,397,487,499,997,1249,1279,1459,1993,1999,2503,2539,2557,2917,4999,5077,5113} : Finset ℕ)
  · simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals norm_num [W,B]
  · simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hx
    obtain ⟨h3,h7,h13,h19,h31,h37,h61,h73,h79,h127,h157,h199,h313,h397,h487,h499,h997,h1249,h1279,h1459,h1993,h1999,h2503,h2539,h2557,h2917,h4999,h5077,h5113⟩ := hx
    simpa [W,B,h3,h7,h13,h19,h31,h37,h61,h73,h79,h127,h157,h199,h313,h397,h487,h499,h997,h1249,h1279,h1459,h1993,h1999,h2503,h2539,h2557,h2917,h4999,h5077,h5113] using And.intro (one_add_le_B hp) (le_refl (B p))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem nonneg {p : ℕ} (hp : 2≤p) : 0≤W p := by
  have h₁ := (wf hp).1
  have h₂ : (0:ℚ)≤1/(p:ℚ) := by positivity
  linarith

private def Good (p : ℕ) : Prop :=
  p.Prime ∧ ¬3∣p+1 ∧ ¬13∣p+1 ∧ (7∣p+1 → p=13)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem lw {p c q : ℕ} (X : Finset ℕ) (hc : 0<c) (hp : Good p) (hd : c∣p+1)
    (chk : ∀k : Fin (q/c+1),Good (c*k.val-1) → c*k.val-1∈X) : p∈X ∨ q≤p := by
  by_cases hl : q≤p
  · exact Or.inr hl
  obtain ⟨k,he⟩ := hd
  have hle : k≤q/c := (Nat.le_div_iff_mul_le hc).mpr (by rw [Nat.mul_comm]; omega)
  have heq : c*k-1=p := by omega
  have z := chk ⟨k,by omega⟩
  change Good (c*k-1) → c*k-1∈X at z
  rw [heq] at z
  exact Or.inl (z hp)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem step {p c : ℕ} (hp : Good p) (hd : c∣p+1) (hs : W c≠B c) :
    (1+1/(c:ℚ))*W p≤W c := by
  by_cases hx : c∈({3,7,13,19,31,37,61,73,79,127,157,199,313,397,487,499,997,1249,1279,1459,1993,1999,2503,2539,2557,2917,4999,5077,5113} : Finset ℕ)
  · simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (hp.2.1 hd).elim
    · rw [hp.2.2.2 hd]; norm_num [W,B]
    · exact (hp.2.2.1 hd).elim
    · rcases lw (q:=151) {37} (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with h|h
      · simp only [Finset.mem_insert,Finset.mem_singleton] at h
        rcases h with rfl <;> norm_num [W,B]
      · have z := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤151) h)
        exact (mul_le_mul_of_nonneg_left z (by norm_num : (0:ℚ)≤1+1/19)).trans (by norm_num [W,B])
    · rcases lw (q:=619) {61} (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with h|h
      · simp only [Finset.mem_insert,Finset.mem_singleton] at h
        rcases h with rfl <;> norm_num [W,B]
      · have z := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤619) h)
        exact (mul_le_mul_of_nonneg_left z (by norm_num : (0:ℚ)≤1+1/31)).trans (by norm_num [W,B])
    · rcases lw (q:=739) {73} (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with h|h
      · simp only [Finset.mem_insert,Finset.mem_singleton] at h
        rcases h with rfl <;> norm_num [W,B]
      · have z := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤739) h)
        exact (mul_le_mul_of_nonneg_left z (by norm_num : (0:ℚ)≤1+1/37)).trans (by norm_num [W,B])
    · rcases lw (q:=1951) {487} (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with h|h
      · simp only [Finset.mem_insert,Finset.mem_singleton] at h
        rcases h with rfl <;> norm_num [W,B]
      · have z := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤1951) h)
        exact (mul_le_mul_of_nonneg_left z (by norm_num : (0:ℚ)≤1+1/61)).trans (by norm_num [W,B])
    · rcases lw (q:=5839) {1459} (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with h|h
      · simp only [Finset.mem_insert,Finset.mem_singleton] at h
        rcases h with rfl <;> norm_num [W,B]
      · have z := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤5839) h)
        exact (mul_le_mul_of_nonneg_left z (by norm_num : (0:ℚ)≤1+1/73)).trans (by norm_num [W,B])
    · rcases lw (q:=631) {157} (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with h|h
      · simp only [Finset.mem_insert,Finset.mem_singleton] at h
        rcases h with rfl <;> norm_num [W,B]
      · have z := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤631) h)
        exact (mul_le_mul_of_nonneg_left z (by norm_num : (0:ℚ)≤1+1/79)).trans (by norm_num [W,B])
    · rcases lw (q:=7873) {2539} (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with h|h
      · simp only [Finset.mem_insert,Finset.mem_singleton] at h
        rcases h with rfl <;> norm_num [W,B]
      · have z := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤7873) h)
        exact (mul_le_mul_of_nonneg_left z (by norm_num : (0:ℚ)≤1+1/127)).trans (by norm_num [W,B])
    · rcases lw (q:=5023) {313} (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with h|h
      · simp only [Finset.mem_insert,Finset.mem_singleton] at h
        rcases h with rfl <;> norm_num [W,B]
      · have z := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤5023) h)
        exact (mul_le_mul_of_nonneg_left z (by norm_num : (0:ℚ)≤1+1/157)).trans (by norm_num [W,B])
    · rcases lw (q:=6367) {397} (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with h|h
      · simp only [Finset.mem_insert,Finset.mem_singleton] at h
        rcases h with rfl <;> norm_num [W,B]
      · have z := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤6367) h)
        exact (mul_le_mul_of_nonneg_left z (by norm_num : (0:ℚ)≤1+1/199)).trans (by norm_num [W,B])
    · rcases lw (q:=15649) {2503} (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with h|h
      · simp only [Finset.mem_insert,Finset.mem_singleton] at h
        rcases h with rfl <;> norm_num [W,B]
      · have z := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤15649) h)
        exact (mul_le_mul_of_nonneg_left z (by norm_num : (0:ℚ)≤1+1/313)).trans (by norm_num [W,B])
    · rcases lw (q:=12703) ∅ (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with h|h
      · exact (Finset.notMem_empty p h).elim
      · have z := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤12703) h)
        exact (mul_le_mul_of_nonneg_left z (by norm_num : (0:ℚ)≤1+1/397)).trans (by norm_num [W,B])
    · rcases lw (q:=9739) ∅ (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with h|h
      · exact (Finset.notMem_empty p h).elim
      · have z := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤9739) h)
        exact (mul_le_mul_of_nonneg_left z (by norm_num : (0:ℚ)≤1+1/487)).trans (by norm_num [W,B])
    · rcases lw (q:=30937) {997} (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with h|h
      · simp only [Finset.mem_insert,Finset.mem_singleton] at h
        rcases h with rfl <;> norm_num [W,B]
      · have z := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤30937) h)
        exact (mul_le_mul_of_nonneg_left z (by norm_num : (0:ℚ)≤1+1/499)).trans (by norm_num [W,B])
    · rcases lw (q:=43867) {1993} (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with h|h
      · simp only [Finset.mem_insert,Finset.mem_singleton] at h
        rcases h with rfl <;> norm_num [W,B]
      · have z := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤43867) h)
        exact (mul_le_mul_of_nonneg_left z (by norm_num : (0:ℚ)≤1+1/997)).trans (by norm_num [W,B])
    · rcases lw (q:=24979) ∅ (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with h|h
      · exact (Finset.notMem_empty p h).elim
      · have z := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤24979) h)
        exact (mul_le_mul_of_nonneg_left z (by norm_num : (0:ℚ)≤1+1/1249)).trans (by norm_num [W,B])
    · rcases lw (q:=25579) {2557} (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with h|h
      · simp only [Finset.mem_insert,Finset.mem_singleton] at h
        rcases h with rfl <;> norm_num [W,B]
      · have z := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤25579) h)
        exact (mul_le_mul_of_nonneg_left z (by norm_num : (0:ℚ)≤1+1/1279)).trans (by norm_num [W,B])
    · rcases lw (q:=29179) {2917} (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with h|h
      · simp only [Finset.mem_insert,Finset.mem_singleton] at h
        rcases h with rfl <;> norm_num [W,B]
      · have z := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤29179) h)
        exact (mul_le_mul_of_nonneg_left z (by norm_num : (0:ℚ)≤1+1/1459)).trans (by norm_num [W,B])
    · rcases lw (q:=87691) ∅ (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with h|h
      · exact (Finset.notMem_empty p h).elim
      · have z := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤87691) h)
        exact (mul_le_mul_of_nonneg_left z (by norm_num : (0:ℚ)≤1+1/1993)).trans (by norm_num [W,B])
    · rcases lw (q:=15991) ∅ (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with h|h
      · exact (Finset.notMem_empty p h).elim
      · have z := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤15991) h)
        exact (mul_le_mul_of_nonneg_left z (by norm_num : (0:ℚ)≤1+1/1999)).trans (by norm_num [W,B])
    · rcases lw (q:=20023) ∅ (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with h|h
      · exact (Finset.notMem_empty p h).elim
      · have z := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤20023) h)
        exact (mul_le_mul_of_nonneg_left z (by norm_num : (0:ℚ)≤1+1/2503)).trans (by norm_num [W,B])
    · rcases lw (q:=126949) {5077} (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with h|h
      · simp only [Finset.mem_insert,Finset.mem_singleton] at h
        rcases h with rfl <;> norm_num [W,B]
      · have z := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤126949) h)
        exact (mul_le_mul_of_nonneg_left z (by norm_num : (0:ℚ)≤1+1/2539)).trans (by norm_num [W,B])
    · rcases lw (q:=112507) {5113} (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with h|h
      · simp only [Finset.mem_insert,Finset.mem_singleton] at h
        rcases h with rfl <;> norm_num [W,B]
      · have z := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤112507) h)
        exact (mul_le_mul_of_nonneg_left z (by norm_num : (0:ℚ)≤1+1/2557)).trans (by norm_num [W,B])
    · rcases lw (q:=128347) ∅ (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with h|h
      · exact (Finset.notMem_empty p h).elim
      · have z := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤128347) h)
        exact (mul_le_mul_of_nonneg_left z (by norm_num : (0:ℚ)≤1+1/2917)).trans (by norm_num [W,B])
    · rcases lw (q:=189961) ∅ (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with h|h
      · exact (Finset.notMem_empty p h).elim
      · have z := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤189961) h)
        exact (mul_le_mul_of_nonneg_left z (by norm_num : (0:ℚ)≤1+1/4999)).trans (by norm_num [W,B])
    · rcases lw (q:=436621) ∅ (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with h|h
      · exact (Finset.notMem_empty p h).elim
      · have z := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤436621) h)
        exact (mul_le_mul_of_nonneg_left z (by norm_num : (0:ℚ)≤1+1/5077)).trans (by norm_num [W,B])
    · rcases lw (q:=40903) ∅ (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with h|h
      · exact (Finset.notMem_empty p h).elim
      · have z := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤40903) h)
        exact (mul_le_mul_of_nonneg_left z (by norm_num : (0:ℚ)≤1+1/5113)).trans (by norm_num [W,B])
  · simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hx
    obtain ⟨h3,h7,h13,h19,h31,h37,h61,h73,h79,h127,h157,h199,h313,h397,h487,h499,h997,h1249,h1279,h1459,h1993,h1999,h2503,h2539,h2557,h2917,h4999,h5077,h5113⟩ := hx
    exact (hs (by simp [W,h3,h7,h13,h19,h31,h37,h61,h73,h79,h127,h157,h199,h313,h397,h487,h499,h997,h1249,h1279,h1459,h1993,h1999,h2503,h2539,h2557,h2917,h4999,h5077,h5113])).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem smooth : Bound 1 ((2597301565578304867532800000000/2310142739198343090412726181853)*((107374182400000000/106530248164928049)*((1802240000000/1794754746369)*((190000000000000000/189785718027990261)*((250000000000000/249985000224999)*((244140625/244123047)*((312500/312499)*((781250/781249)*(1953125/1953122))))))))) := by
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=16) Q {19,79,1279,5119,20479,81919} (by decide : 3≤5^1) hp hf (by intro k; fin_cases k <;> norm_num) (by decide)
    exact h.trans (by norm_num [W,B])
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=13) Q {199,12799,51199} (by decide : 3≤5^2) hp hf (by intro k; fin_cases k <;> norm_num) (by decide)
    exact h.trans (by norm_num [W,B])
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=11) Q {499,1999} (by decide : 3≤5^3) hp hf (by intro k; fin_cases k <;> norm_num) (by decide)
    exact h.trans (by norm_num [W,B])
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=8) Q {1249,4999,79999} (by decide : 3≤5^4) hp hf (by intro k; fin_cases k <;> norm_num) (by decide)
    exact h.trans (by norm_num [W,B])
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=6) Q {49999,199999} (by decide : 3≤5^5) hp hf (by intro k; fin_cases k <;> norm_num) (by decide)
    exact h.trans (by norm_num [W,B])
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=4) Q {31249} (by decide : 3≤5^6) hp hf (by intro k; fin_cases k <;> norm_num) (by decide)
    exact h.trans (by norm_num [W,B])
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=3) Q ∅ (by decide : 3≤5^7) hp hf (by intro k; fin_cases k <;> norm_num) (by decide)
    exact h.trans (by norm_num [W,B])
  apply merge (by norm_num)
  · intro Q hp hf
    have h := fixed_slice (K:=2) Q ∅ (by decide : 3≤5^8) hp hf (by intro k; fin_cases k <;> norm_num) (by decide)
    exact h.trans (by norm_num [W,B])
  intro Q hp hf
  have wt : (∏ p∈Q,W p) ≤ ∏ p∈Q,B p := Finset.prod_le_prod (fun p hh => by
    have h₁ := (wf (hp p hh).two_le).1
    have h₂ : (0:ℚ)≤1/(p:ℚ) := by positivity
    linarith) (fun p hh => (wf (hp p hh).two_le).2)
  exact (wt.trans (zleaf_bound (z:=5) (by decide) 9 (by decide) Q hf)).trans (by norm_num)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem impossible {a e q : ℕ} {P : Finset ℕ} (hP : ∀p∈P,p.Prime ∧ p≠2)
    (h5 : 5∉P) (E : OddFiveSupply.balance a e P) (hm : a%4=2) (ev : e%4=2)
    (ha : 20≤a) (he : 10≤e) (qP : q∈P) (qd : 3∣q+1) (hcase : 149≤q) : False := by
  classical
  let C : ℚ := 125/124
  let V (p : ℕ) : ℚ := if p=q then min (B p) C else W p
  have q3 : q%3=2 := by omega
  have qn : q≠3 := by omega
  have wq : W q=B q := by simp [W,show q≠3 by omega,show q≠7 by omega,show q≠13 by omega,show q≠19 by omega,show q≠31 by omega,show q≠37 by omega,show q≠61 by omega,show q≠73 by omega,show q≠79 by omega,show q≠127 by omega,show q≠157 by omega,show q≠199 by omega,show q≠313 by omega,show q≠397 by omega,show q≠487 by omega,show q≠499 by omega,show q≠997 by omega,show q≠1249 by omega,show q≠1279 by omega,show q≠1459 by omega,show q≠1993 by omega,show q≠1999 by omega,show q≠2503 by omega,show q≠2539 by omega,show q≠2557 by omega,show q≠2917 by omega,show q≠4999 by omega,show q≠5077 by omega,show q≠5113 by omega]
  have qcost : 1+1/(q:ℚ)≤C := by
    have z := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<149) (show (149:ℚ)≤q by exact_mod_cast hcase)
    dsimp [C]
    linarith
  have vlow (p : ℕ) (hp : 2≤p) : 1+1/(p:ℚ) ≤ V p ∧ V p≤B p := by
    by_cases h : p=q
    · subst p
      simp only [V,if_pos rfl]
      exact ⟨le_min (one_add_le_B hp) qcost, min_le_left _ _⟩
    · simpa [V,h] using wf hp
  have vw (p : ℕ) : V p≤W p := by
    by_cases h : p=q
    · simpa [V,h,wq] using (min_le_left (B q) C)
    · simp [V,h]
  have hpos (p : ℕ) (hp : p∈P) : 0<V p := lt_of_lt_of_le (by positivity) (vlow p (hP p hp).1.two_le).1
  have d13 : 13∣1+5^e := (by decide : 13∣1+5^2).trans (one_add_pow_dvd_of_odd_mul ev)
  obtain ⟨_,_,uniq,_,_,_,root,used⟩ := facts hP (hK5 e) E
  have c13 := root 13 (by decide) (by decide) (by decide) d13
  have good {p : ℕ} (hp : p∈P) (h3 : ¬3∣p+1) : Good p := by
    refine ⟨(hP p hp).1,h3,used 13 (by decide) (by decide) (by decide) d13 p hp,?_⟩
    · exact fun d => uniq 7 (by decide) (by decide) (by decide) p hp 13 c13 d (by decide)
  obtain ⟨L,hLP,hl,hmass⟩ := master_gen hP (hK5 e) (by positivity) E V (fun p hp => vlow p (hP p hp).1.two_le) (fun p hp c hc hd least hsp => by
    by_cases d3 : 3∣p+1
    · have pq := uniq 3 (by decide) (by decide) (by decide) p hp q qP d3 qd
      have cap := least 3 (by decide) (by decide) (by decide) d3
      have c2 := (hP c hc).1.two_le
      have cn := (hP c hc).2
      have ce : c=3 := by omega
      subst c
      rw [pq,show V q=min (B q) C by simp [V],show V 3=W 3 by simp [V,Ne.symm qn]]
      exact (mul_le_mul_of_nonneg_left (min_le_right (B q) C) (by norm_num : (0:ℚ)≤1+1/3)).trans (by norm_num [C,W,B])
    · by_cases cq : c=q
      · subst c
        have vb : V q=min (B q) C := by simp [V]
        rw [vb] at hsp ⊢
        have bc : C≤B q := le_of_not_ge (fun h => hsp (min_eq_left h))
        rw [min_eq_right bc]
        exact (mul_le_mul_of_nonneg_left (vlow p (hP p hp).1.two_le).2 (by positivity)).trans
          (EvenCapRules.edge hP h5 E hm ev qP qd hcase hp hd)
      · have cw : V c=W c := by simp [V,cq]
        rw [cw] at hsp ⊢
        exact (mul_le_mul_of_nonneg_left (vw p) (by positivity)).trans (step (good hp d3) hd hsp))
  let M := L.filter (fun p => ∃ k, p+1=2^k)
  let Z := L.filter (fun p => ¬ ∃ k, p+1=2^k)
  have hmP (p : ℕ) (hh : p∈M) := hLP (Finset.mem_filter.mp hh).1
  have hzP (p : ℕ) (hh : p∈Z) := hLP (Finset.mem_filter.mp hh).1
  have hM := mersenne_bound W M (fun p hh => (hP p (hmP p hh)).1)
    (fun p hh => (Finset.mem_filter.mp hh).2)
    (fun p hh => ⟨lt_of_lt_of_le (hpos p (hmP p hh)) (vw p),(wf (hP p (hmP p hh)).1.two_le).2⟩) (by norm_num [W,B])
  have hZ := smooth Z (fun p hh => (hP p (hzP p hh)).1) (fun p hh =>
    zleaf_form (by decide) (by decide) (hP p (hzP p hh)).1 (hP p (hzP p hh)).2
      (hl p (Finset.mem_filter.mp hh).1) (Finset.mem_filter.mp hh).2)
  have hfull := mul_le_mul hM hZ
    (Finset.prod_nonneg fun p hh => ((hpos p (hzP p hh)).trans_le (vw p)).le) (by norm_num [W,B])
  change (∏ p ∈ L with ∃ k, p+1=2^k, W p) * (∏ p ∈ L with ¬ ∃ k,p+1=2^k, W p) ≤ _ at hfull
  rw [Finset.prod_filter_mul_prod_filter_not] at hfull
  have hpow2 := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) ha
  have hpow5 := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤5) he
  have ht : (1:ℚ)+1/2^a ≤ 1048577/1048576 := by
    have := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<2^20) hpow2
    norm_num [one_div] at this ⊢
    linarith only [this]
  have hs : ((1+5^e:ℕ):ℚ)/(5^e:ℕ) ≤ 9765626/9765625 := by
    push_cast
    rw [div_le_iff₀ (by positivity)]
    norm_num at hpow5
    linarith
  have allVW := Finset.prod_le_prod (s:=L) (f:=V) (g:=W) (fun p hp => (hpos p (hLP hp)).le) (fun p _ => vw p)
  have z := hmass.trans (mul_le_mul (mul_le_mul ht hs (by positivity) (by norm_num)) (allVW.trans hfull)
    (Finset.prod_nonneg fun p hh => (hpos p (hLP hh)).le) (by norm_num))
  norm_num [W,B] at z


end EvenCaseHigh

/- A finite rational Graham weight table for even five-exponents. -/
namespace EvenCaseOneThirteen
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main
private def B (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)
private def W (p : ℕ) : ℚ :=
  if p=3 then 19/14 else
  if p=7 then 16/13 else
  if p=13 then 14/13 else
  if p=19 then 20/19 else
  if p=31 then 5120/4869 else
  if p=37 then 760/729 else
  if p=61 then 4960/4869 else
  if p=73 then 740/729 else
  if p=79 then 1280/1251 else
  if p=127 then 1280/1269 else
  if p=157 then 1264/1251 else
  if p=199 then 6400/6351 else
  if p=313 then 1256/1251 else
  if p=397 then 6368/6351 else
  if p=487 then 4880/4869 else
  B p

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem wf {p : ℕ} (hp : 2≤p) : 1+1/(p:ℚ)≤W p ∧ W p≤B p := by
  by_cases hx : p∈({3,7,13,19,31,37,61,73,79,127,157,199,313,397,487} : Finset ℕ)
  · simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals norm_num [W,B]
  · simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hx
    obtain ⟨h3,h7,h13,h19,h31,h37,h61,h73,h79,h127,h157,h199,h313,h397,h487⟩ := hx
    simpa [W,B,h3,h7,h13,h19,h31,h37,h61,h73,h79,h127,h157,h199,h313,h397,h487] using And.intro (one_add_le_B hp) (le_refl (B p))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem nonneg {p : ℕ} (hp : 2≤p) : 0≤W p := by
  have h₁ := (wf hp).1
  have h₂ : (0:ℚ)≤1/(p:ℚ) := by positivity
  linarith

private def Good (p : ℕ) : Prop :=
  p.Prime ∧ ¬3∣p+1 ∧ ¬13∣p+1 ∧ (7∣p+1 → p=13) ∧ ¬19∣p+1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem lw {p c q : ℕ} (X : Finset ℕ) (hc : 0<c) (hp : Good p) (hd : c∣p+1)
    (chk : ∀k : Fin (q/c+1),Good (c*k.val-1) → c*k.val-1∈X) : p∈X ∨ q≤p := by
  by_cases hl : q≤p
  · exact Or.inr hl
  obtain ⟨k,he⟩ := hd
  have hle : k≤q/c := (Nat.le_div_iff_mul_le hc).mpr (by rw [Nat.mul_comm]; omega)
  have heq : c*k-1=p := by omega
  have z := chk ⟨k,by omega⟩
  change Good (c*k-1) → c*k-1∈X at z
  rw [heq] at z
  exact Or.inl (z hp)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem step {p c : ℕ} (hp : Good p) (hd : c∣p+1) (hs : W c≠B c) :
    (1+1/(c:ℚ))*W p≤W c := by
  by_cases hx : c∈({3,7,13,19,31,37,61,73,79,127,157,199,313,397,487} : Finset ℕ)
  · simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (hp.2.1 hd).elim
    · rw [hp.2.2.2.1 hd]; norm_num [W,B]
    · exact (hp.2.2.1 hd).elim
    · exact (hp.2.2.2.2 hd).elim
    · rcases lw (q:=619) {61} (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with h|h
      · simp only [Finset.mem_insert,Finset.mem_singleton] at h
        rcases h with rfl <;> norm_num [W,B]
      · have z := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤619) h)
        exact (mul_le_mul_of_nonneg_left z (by norm_num : (0:ℚ)≤1+1/31)).trans (by norm_num [W,B])
    · rcases lw (q:=739) {73} (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with h|h
      · simp only [Finset.mem_insert,Finset.mem_singleton] at h
        rcases h with rfl <;> norm_num [W,B]
      · have z := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤739) h)
        exact (mul_le_mul_of_nonneg_left z (by norm_num : (0:ℚ)≤1+1/37)).trans (by norm_num [W,B])
    · rcases lw (q:=1951) {487} (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with h|h
      · simp only [Finset.mem_insert,Finset.mem_singleton] at h
        rcases h with rfl <;> norm_num [W,B]
      · have z := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤1951) h)
        exact (mul_le_mul_of_nonneg_left z (by norm_num : (0:ℚ)≤1+1/61)).trans (by norm_num [W,B])
    · rcases lw (q:=1459) ∅ (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with h|h
      · exact (Finset.notMem_empty p h).elim
      · have z := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤1459) h)
        exact (mul_le_mul_of_nonneg_left z (by norm_num : (0:ℚ)≤1+1/73)).trans (by norm_num [W,B])
    · rcases lw (q:=631) {157} (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with h|h
      · simp only [Finset.mem_insert,Finset.mem_singleton] at h
        rcases h with rfl <;> norm_num [W,B]
      · have z := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤631) h)
        exact (mul_le_mul_of_nonneg_left z (by norm_num : (0:ℚ)≤1+1/79)).trans (by norm_num [W,B])
    · rcases lw (q:=2539) ∅ (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with h|h
      · exact (Finset.notMem_empty p h).elim
      · have z := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤2539) h)
        exact (mul_le_mul_of_nonneg_left z (by norm_num : (0:ℚ)≤1+1/127)).trans (by norm_num [W,B])
    · rcases lw (q:=5023) {313} (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with h|h
      · simp only [Finset.mem_insert,Finset.mem_singleton] at h
        rcases h with rfl <;> norm_num [W,B]
      · have z := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤5023) h)
        exact (mul_le_mul_of_nonneg_left z (by norm_num : (0:ℚ)≤1+1/157)).trans (by norm_num [W,B])
    · rcases lw (q:=6367) {397} (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with h|h
      · simp only [Finset.mem_insert,Finset.mem_singleton] at h
        rcases h with rfl <;> norm_num [W,B]
      · have z := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤6367) h)
        exact (mul_le_mul_of_nonneg_left z (by norm_num : (0:ℚ)≤1+1/199)).trans (by norm_num [W,B])
    · rcases lw (q:=2503) ∅ (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with h|h
      · exact (Finset.notMem_empty p h).elim
      · have z := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤2503) h)
        exact (mul_le_mul_of_nonneg_left z (by norm_num : (0:ℚ)≤1+1/313)).trans (by norm_num [W,B])
    · rcases lw (q:=12703) ∅ (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with h|h
      · exact (Finset.notMem_empty p h).elim
      · have z := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤12703) h)
        exact (mul_le_mul_of_nonneg_left z (by norm_num : (0:ℚ)≤1+1/397)).trans (by norm_num [W,B])
    · rcases lw (q:=9739) ∅ (by decide) hp hd (by intro k; fin_cases k <;> norm_num [Good]) with h|h
      · exact (Finset.notMem_empty p h).elim
      · have z := (wf hp.1.two_le).2.trans (B_anti (by decide : 2≤9739) h)
        exact (mul_le_mul_of_nonneg_left z (by norm_num : (0:ℚ)≤1+1/487)).trans (by norm_num [W,B])
  · simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hx
    obtain ⟨h3,h7,h13,h19,h31,h37,h61,h73,h79,h127,h157,h199,h313,h397,h487⟩ := hx
    exact (hs (by simp [W,h3,h7,h13,h19,h31,h37,h61,h73,h79,h127,h157,h199,h313,h397,h487])).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
private theorem smooth : Bound 1 ((214748364800000/198960646860711)*((20480000/20316849)*((1000000000/994755249)*((488281250/487207539)*((12500/12499)*((244140625/244117188)*(78125/78122))))))) := by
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

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem impossible {a e q : ℕ} {P : Finset ℕ} (hP : ∀p∈P,p.Prime ∧ p≠2)
    (h5 : 5∉P) (E : OddFiveSupply.balance a e P) (hm : a%4=2) (ev : e%4=2)
    (ha : 20≤a) (he : 10≤e) (qP : q∈P) (qd : 3∣q+1) (hcase : q=113) : False := by
  classical
  let C : ℚ := 57/56
  let V (p : ℕ) : ℚ := if p=q then min (B p) C else W p
  have q3 : q%3=2 := by omega
  have qn : q≠3 := by omega
  have wq : W q=B q := by simp [W,show q≠3 by omega,show q≠7 by omega,show q≠13 by omega,show q≠19 by omega,show q≠31 by omega,show q≠37 by omega,show q≠61 by omega,show q≠73 by omega,show q≠79 by omega,show q≠127 by omega,show q≠157 by omega,show q≠199 by omega,show q≠313 by omega,show q≠397 by omega,show q≠487 by omega]
  have qcost : 1+1/(q:ℚ)≤C := by
    rw [hcase]; norm_num [C]
  have vlow (p : ℕ) (hp : 2≤p) : 1+1/(p:ℚ) ≤ V p ∧ V p≤B p := by
    by_cases h : p=q
    · subst p
      simp only [V,if_pos rfl]
      exact ⟨le_min (one_add_le_B hp) qcost, min_le_left _ _⟩
    · simpa [V,h] using wf hp
  have vw (p : ℕ) : V p≤W p := by
    by_cases h : p=q
    · simpa [V,h,wq] using (min_le_left (B q) C)
    · simp [V,h]
  have hpos (p : ℕ) (hp : p∈P) : 0<V p := lt_of_lt_of_le (by positivity) (vlow p (hP p hp).1.two_le).1
  have d13 : 13∣1+5^e := (by decide : 13∣1+5^2).trans (one_add_pow_dvd_of_odd_mul ev)
  obtain ⟨_,_,uniq,_,_,_,root,used⟩ := facts hP (hK5 e) E
  have c13 := root 13 (by decide) (by decide) (by decide) d13
  have good {p : ℕ} (hp : p∈P) (h3 : ¬3∣p+1) : Good p := by
    refine ⟨(hP p hp).1,h3,used 13 (by decide) (by decide) (by decide) d13 p hp,?_,?_⟩
    · exact fun d => uniq 7 (by decide) (by decide) (by decide) p hp 13 c13 d (by decide)
    · intro d
      have same := uniq 19 (by decide) (by decide) (by decide) p hp q qP d (by rw [hcase]; decide)
      exact h3 (same ▸ qd)
  obtain ⟨L,hLP,hl,hmass⟩ := master_gen hP (hK5 e) (by positivity) E V (fun p hp => vlow p (hP p hp).1.two_le) (fun p hp c hc hd least hsp => by
    by_cases d3 : 3∣p+1
    · have pq := uniq 3 (by decide) (by decide) (by decide) p hp q qP d3 qd
      have cap := least 3 (by decide) (by decide) (by decide) d3
      have c2 := (hP c hc).1.two_le
      have cn := (hP c hc).2
      have ce : c=3 := by omega
      subst c
      rw [pq,show V q=min (B q) C by simp [V],show V 3=W 3 by simp [V,Ne.symm qn]]
      exact (mul_le_mul_of_nonneg_left (min_le_right (B q) C) (by norm_num : (0:ℚ)≤1+1/3)).trans (by norm_num [C,W,B])
    · by_cases cq : c=q
      · subst c
        have vb : V q=min (B q) C := by simp [V]
        rw [vb] at hsp ⊢
        have bc : C≤B q := le_of_not_ge (fun h => hsp (min_eq_left h))
        rw [min_eq_right bc]
        have eq : B q=C := by rw [hcase]; norm_num [B,C]
        exact (hsp (show min (B q) C = B q from min_eq_left eq.le)).elim
      · have cw : V c=W c := by simp [V,cq]
        rw [cw] at hsp ⊢
        exact (mul_le_mul_of_nonneg_left (vw p) (by positivity)).trans (step (good hp d3) hd hsp))
  let M := L.filter (fun p => ∃ k, p+1=2^k)
  let Z := L.filter (fun p => ¬ ∃ k, p+1=2^k)
  have hmP (p : ℕ) (hh : p∈M) := hLP (Finset.mem_filter.mp hh).1
  have hzP (p : ℕ) (hh : p∈Z) := hLP (Finset.mem_filter.mp hh).1
  have hM := mersenne_bound W M (fun p hh => (hP p (hmP p hh)).1)
    (fun p hh => (Finset.mem_filter.mp hh).2)
    (fun p hh => ⟨lt_of_lt_of_le (hpos p (hmP p hh)) (vw p),(wf (hP p (hmP p hh)).1.two_le).2⟩) (by norm_num [W,B])
  have hZ := smooth Z (fun p hh => (hP p (hzP p hh)).1) (fun p hh =>
    zleaf_form (by decide) (by decide) (hP p (hzP p hh)).1 (hP p (hzP p hh)).2
      (hl p (Finset.mem_filter.mp hh).1) (Finset.mem_filter.mp hh).2)
  have hfull := mul_le_mul hM hZ
    (Finset.prod_nonneg fun p hh => ((hpos p (hzP p hh)).trans_le (vw p)).le) (by norm_num [W,B])
  change (∏ p ∈ L with ∃ k, p+1=2^k, W p) * (∏ p ∈ L with ¬ ∃ k,p+1=2^k, W p) ≤ _ at hfull
  rw [Finset.prod_filter_mul_prod_filter_not] at hfull
  have hpow2 := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) ha
  have hpow5 := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤5) he
  have ht : (1:ℚ)+1/2^a ≤ 1048577/1048576 := by
    have := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<2^20) hpow2
    norm_num [one_div] at this ⊢
    linarith only [this]
  have hs : ((1+5^e:ℕ):ℚ)/(5^e:ℕ) ≤ 9765626/9765625 := by
    push_cast
    rw [div_le_iff₀ (by positivity)]
    norm_num at hpow5
    linarith
  have allVW := Finset.prod_le_prod (s:=L) (f:=V) (g:=W) (fun p hp => (hpos p (hLP hp)).le) (fun p _ => vw p)
  have z := hmass.trans (mul_le_mul (mul_le_mul ht hs (by positivity) (by norm_num)) (allVW.trans hfull)
    (Finset.prod_nonneg fun p hh => (hpos p (hLP hh)).le) (by norm_num))
  norm_num [W,B] at z


end EvenCaseOneThirteen

/- Five candidates for the prime supplying three in the large even-exponent family. -/
namespace EvenFiveSuppliers
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

theorem five_suppliers {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (he : 10≤n.factorization 5) (ev : n.factorization 5%4=2) (ha : 20≤padicValNat 2 n) :
    ∃q r : ℕ, q∈([11,23,29,47,59] : List ℕ) ∧
      q.Prime ∧ q∣n ∧ 3∣q+1 ∧ r.Prime ∧ r∣n ∧ ∃j : ℕ, r+1=(6*j+4)*q := by
  obtain ⟨hP,h5,E⟩ := setup hn hs
  obtain ⟨q,hq,three,bound⟩ := EvenMarkedThirteen.small_three hP E (by omega) (by omega) ev
  have hm := EvenMarkedThirteen.two_mod_four hn hs (by omega) ev (by omega)
  have small : q<149 := lt_of_not_ge (EvenCaseHigh.impossible hP h5 E hm ev ha he hq three)
  have n113 : q ≠ 113 := EvenCaseOneThirteen.impossible hP h5 E hm ev ha he hq three
  have part := filter_supplier hP E ev hq (fun e => h5 (e ▸ hq)) three (by omega)
  have chosen : q∈([11,23,29,47,59] : List ℕ) := by
    simp only [feasible,List.mem_cons,List.not_mem_nil,or_false] at part ⊢
    rcases part with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> omega
  obtain ⟨r,hr,edge,_,_⟩ := EvenMarkedThirteen.source_of_supplier hP h5 E hm ev hq three
  have divides {x : ℕ} (hx : x∈(n.primeFactors.erase 2).filter (fun p => p∉({5}:Finset ℕ))) : x∣n :=
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hx).1)
  exact ⟨q,r,chosen,(hP q hq).1,divides hq,three,(hP r hr).1,divides hr,edge⟩

end EvenFiveSuppliers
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

/- The five-supplier conclusion also covers all small exponents. -/
namespace EvenFiveSuppliers
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

/-- The weight estimates apply at every possible pair of exponents in this family. -/
theorem lower_exponents {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (he : 2<n.factorization 5)
    (ev : n.factorization 5%4=2) : 20≤padicValNat 2 n ∧ 10≤n.factorization 5 := by
  let a := padicValNat 2 n
  let e := n.factorization 5
  let P := (n.primeFactors.erase 2).filter (fun p => p∉({5}:Finset ℕ))
  obtain ⟨hP,_,E⟩ := setup hn hs
  have bal : (2^a+1)*(1+5^e)*∏p∈P,(p+1)=2^(a+1)*5^e*∏p∈P,p := E
  obtain ⟨follows,bin,uniq,_,_,_,five,_⟩ := facts hP (hK5 e) bal
  have e6 : e%12≠6 := (core5_residues hP bal).2.1
  change 2<e at he
  change e%4=2 at ev
  have m : a%4=2 := EvenMarkedThirteen.all_two_mod_four hn hs he ev
  have root13 : 13∣1+5^e := (by decide : 13∣1+5^2).trans (one_add_pow_dvd_of_odd_mul ev)
  have h13 := five 13 (by decide) (by decide) (by decide) root13
  have h7 := follows 7 (by decide) (by decide) (by decide) 13 h13 (by decide)
  change 20≤a ∧ 10≤e
  refine ⟨?_,by omega⟩
  by_contra! small
  have twice : ¬13∣2^a+1 := fun h => S_sq hP (hK5 e) bal (by decide : Nat.Prime 13)
    (by decide) (by decide) ((mul_dvd_mul h root13).mul_right _)
  rcases (show a=2 ∨ a=6 ∨ a=10 ∨ a=14 ∨ a=18 by omega) with h|h|h|h|h
  · have p8 : 8∣∏p∈P,(p+1) := Finset.dvd_prod_of_mem (fun p : ℕ => p+1) h7
    obtain ⟨k,hk⟩ := (show Odd (5^e) from (by decide : Odd 5).pow)
    have e2 : 2∣1+5^e := ⟨k+1,by omega⟩
    have p16 : 16∣(2^a+1)*(1+5^e)*∏p∈P,(p+1) := by
      rw [Nat.mul_assoc]
      exact (mul_dvd_mul e2 p8).mul_left _
    rw [bal,h] at p16
    have d : 8*2 ∣ 8*(5^e*∏p∈P,p) := by norm_num [Nat.mul_assoc] at p16 ⊢; exact p16
    rcases Nat.prime_two.dvd_mul.mp (Nat.dvd_of_mul_dvd_mul_left (by decide : 0<8) d) with hd|hd
    · exact (by decide : ¬2∣5) (Nat.prime_two.dvd_of_dvd_pow hd)
    · obtain ⟨p,hp,pd⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp hd
      exact (hP p hp).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hP p hp).1).mp pd).symm
  · exact twice (by rw [h]; decide)
  · have h41 := bin 41 (by decide) (by decide) (by decide) (by rw [h]; decide)
    exact (by decide : 13≠41) (uniq 7 (by decide) (by decide) (by decide) 13 h13 41 h41 (by decide) (by decide))
  · have h29 := bin 29 (by decide) (by decide) (by decide) (by rw [h]; decide)
    have h113 := bin 113 (by decide) (by decide) (by decide) (by rw [h]; decide)
    exact (by decide : 29≠113) (uniq 3 (by decide) (by decide) (by decide) 29 h29 113 h113 (by decide) (by decide))
  · exact twice (by rw [h]; decide)

theorem five_suppliers_unconditional {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (he : 2<n.factorization 5)
    (ev : n.factorization 5%4=2) :
    ∃q r : ℕ, q∈([11,23,29,47,59] : List ℕ) ∧
      q.Prime ∧ q∣n ∧ 3∣q+1 ∧ r.Prime ∧ r∣n ∧ ∃j : ℕ, r+1=(6*j+4)*q := by
  obtain ⟨ha,e⟩ := lower_exponents hn hs he ev
  exact five_suppliers hn hs e ev ha
end EvenFiveSuppliers

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R3_H2_R1.H1 := by
  intro n hn hs he ev
  exact EvenFiveSuppliers.five_suppliers_unconditional hn hs he ev
