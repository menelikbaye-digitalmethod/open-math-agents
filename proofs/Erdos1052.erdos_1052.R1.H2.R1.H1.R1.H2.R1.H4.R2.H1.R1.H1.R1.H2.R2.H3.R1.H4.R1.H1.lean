import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R2_H3_R1_H4_R1

/-! The two exact 607 balances exclude every allocation with 1000 < j ≤ 2000.
The dyadic bands leave four indices. Two finite forest certificates use the companion
source, and two use the dyadic source. All mass comparisons are rational. -/

open scoped BigOperators

namespace OMA.Weight257Roots
open Finset

def beta (p : ℕ) : ℚ := ((p : ℚ)+1)/((p : ℚ)-1)

def deficit (p : ℕ) : ℚ := 2/((p : ℚ)+1)

private theorem product_of_complements {ι : Type*} (s : Finset ι) (w : ι → ℚ)
    (hw : ∀ i∈s, 0≤ w i ∧ w i≤1) :
    1-(∑ i∈s,w i) ≤ ∏ i∈s,(1-w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have wa := hw a (by simp)
    have ws (i) (hi : i∈s) := hw i (mem_insert_of_mem hi)
    have nonneg : 0 ≤ ∑ i∈s, w i := sum_nonneg fun i hi => (ws i hi).1
    rw [sum_insert ha,prod_insert ha]
    calc
      _ ≤ (1-w a)*(1-∑ i∈s,w i) := by nlinarith [mul_nonneg wa.1 nonneg]
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih ws) (sub_nonneg.mpr wa.2)

private theorem product_bound (s : Finset ℕ) {b : ℚ} (h : ∀p∈s,2≤ p)
    (hb : b<1) (sum_bound : ∑ p∈s,deficit p ≤ b) :
    ∏ p∈s,beta p ≤ 1/(1-b) := by
  have hp (p : ℕ) (m : p∈s) : (2:ℚ) ≤ p := by exact_mod_cast h p m
  have wd (p : ℕ) (m : p∈s) : 0≤ deficit p ∧ deficit p≤1 := by
    have := hp p m
    constructor
    · unfold deficit; positivity
    · unfold deficit
      apply (div_le_iff₀ (by positivity)).mpr
      linarith
  have comp := product_of_complements s deficit wd
  have bridge : ∏ p∈s,beta p = (∏ p∈s,(1-deficit p))⁻¹ := by
    rw [← prod_inv_distrib]
    apply prod_congr rfl
    intro p m
    have := hp p m
    unfold beta deficit
    have eqn : 1-2/((p:ℚ)+1) = ((p:ℚ)-1)/((p:ℚ)+1) := by
      field_simp
      ring
    rw [eqn,inv_div]
  rw [bridge, ← one_div]
  exact one_div_le_one_div_of_le (sub_pos.mpr hb) ((sub_le_sub_left sum_bound 1).trans comp)

private theorem sum_powers (s : Finset ℕ) (m : ℕ) {x : ℚ}
    (hx : 0≤ x) (h1 : x<1) (hm : ∀k∈s,m≤ k) :
    ∑ k∈s,x^k ≤ x^m / (1-x) := by
  let n := s.sup id + 1
  have sub : s ⊆ Ico m n := by
    intro k hk
    have bound : k ≤ s.sup id := le_sup (f:=id) hk
    exact mem_Ico.mpr ⟨hm k hk,by dsimp [n]; omega⟩
  exact (sum_le_sum_of_subset_of_nonneg sub fun i _ _ => pow_nonneg hx i).trans
    (geom_sum_Ico_le_of_lt_one hx h1)

private theorem rectangle_mass (s : Finset (ℕ×ℕ)) (K L : ℕ)
    (h : ∀ z∈s, K≤ z.1 ∧ L≤ z.2) :
    ∑ z∈s, 2*((1/2:ℚ)^z.1*(1/257:ℚ)^z.2) ≤
      2*(((1/2:ℚ)^K/(1-1/2))*((1/257:ℚ)^L/(1-1/257))) := by
  classical
  let A := s.image Prod.fst
  let B := s.image Prod.snd
  have hA := sum_powers A K (x:=(1/2:ℚ)) (by norm_num) (by norm_num) (by
    intro k hk
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hk
    exact (h u hu).1)
  have hB := sum_powers B L (x:=(1/257:ℚ)) (by norm_num) (by norm_num) (by
    intro k hk
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hk
    exact (h u hu).2)
  have sub : s ⊆ A ×ˢ B := by
    intro z hz
    exact mem_product.mpr ⟨mem_image_of_mem _ hz, mem_image_of_mem _ hz⟩
  calc
    _ ≤ ∑ z∈A ×ˢ B, 2*((1/2:ℚ)^z.1*(1/257:ℚ)^z.2) :=
      sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
    _ = 2*((∑ k∈A,(1/2:ℚ)^k)*(∑ l∈B,(1/257:ℚ)^l)) := by
      rw [← mul_sum, sum_product, sum_mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul hA hB (sum_nonneg (fun i _ => by positivity)) (by positivity)

private theorem mixed_repr {p k l : ℕ} (h : p+1=2^k*257^l) :
    deficit p = 2*((1/2:ℚ)^k*(1/257:ℚ)^l) := by
  have e : (p:ℚ)+1=(2:ℚ)^k*(257:ℚ)^l := by exact_mod_cast h
  rw [deficit,e]
  simp [div_eq_mul_inv,mul_comm]

/- Sum of the reciprocals indexed by any rectangle of mixed exponents. -/
theorem mixed_sum_from (s : Finset ℕ) (K L : ℕ)
    (repr : ∀p∈s,∃ k l : ℕ, K≤ k ∧ L≤ l ∧ p+1=2^k*257^l) :
    ∑ p∈s,deficit p ≤ 2*(((1/2:ℚ)^K/(1-1/2))*((1/257:ℚ)^L/(1-1/257))) := by
  classical
  let represents (p : ℕ) (z : ℕ×ℕ) : Prop := p∈s → K≤ z.1 ∧ L≤ z.2 ∧ p+1=2^z.1*257^z.2
  have ex (p : ℕ) : ∃ z : ℕ×ℕ, represents p z := by
    by_cases hp : p∈s
    · obtain ⟨k,l,hk,hl,e⟩ := repr p hp
      exact ⟨(k,l),fun _ => ⟨hk,hl,e⟩⟩
    · exact ⟨(0,0),fun h => (hp h).elim⟩
  choose f hf using ex
  have inj : Set.InjOn f (↑s : Set ℕ) := by
    intro p hp q hq eqf
    have a := (hf p hp).2.2
    have b := (hf q hq).2.2
    rw [eqf,b.symm] at a
    omega
  have terms : ∑ p∈s, deficit p = ∑ z∈s.image f, 2*((1/2:ℚ)^z.1*(1/257:ℚ)^z.2) := by
    rw [sum_image inj]
    exact sum_congr rfl fun p hp => mixed_repr (hf p hp).2.2
  rw [terms]
  exact rectangle_mass (s.image f) K L (by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    exact ⟨(hf p hp).1,(hf p hp).2.1⟩)

/- A dyadic layer above a threshold contributes at most four over the
threshold, uniformly in its fixed odd part. -/
theorem layer_threshold (s : Finset ℕ) {D M : ℕ} (hd : 0< D) (hm : 0< M)
    (repr : ∀p∈s,∃ k : ℕ, p+1=2^k*D) (large : ∀p∈s,M≤ p+1) :
    ∑ p∈s,deficit p ≤ 4/(M:ℚ) := by
  classical
  by_cases empty : s=∅
  · subst s
    simp only [sum_empty]
    positivity
  let represents (p : ℕ) (k : ℕ) : Prop := p∈s → p+1=2^k*D
  have ex (p : ℕ) : ∃ k : ℕ, represents p k := by
    by_cases hs : p∈s
    · obtain ⟨k,hk⟩ := repr p hs
      exact ⟨k,fun _ => hk⟩
    · exact ⟨0,fun h => (hs h).elim⟩
  choose f hf using ex
  have inj : Set.InjOn f (↑s : Set ℕ) := by
    intro p hp q hq hh
    have ep := hf p hp
    rw [hh,← hf q hq] at ep
    omega
  let A := s.image f
  have nonempty : A.Nonempty := (Finset.nonempty_iff_ne_empty.mpr empty).image f
  let k0 := A.min' nonempty
  have k0mem : k0∈A := A.min'_mem nonempty
  obtain ⟨p0,p0m,p0e⟩ := mem_image.mp k0mem
  have max_val : M ≤ 2^k0*D := by
    rw [← p0e, ← hf p0 p0m]
    exact large p0 p0m
  have maxQ : (M:ℚ) ≤ (2:ℚ)^k0*D := by exact_mod_cast max_val
  have sumA := sum_powers A k0 (x:=(1/2:ℚ)) (by norm_num) (by norm_num) (fun k hk => A.min'_le k hk)
  have conv : (∑ p∈s,deficit p) = 2/(D:ℚ)*(∑ k∈A,(1/2:ℚ)^k) := by
    rw [mul_sum,sum_image inj]
    apply sum_congr rfl
    intro p hp
    have ep : (p:ℚ)+1=(2:ℚ)^f p*(D:ℚ) := by exact_mod_cast hf p hp
    rw [deficit,ep]
    simp [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]
  calc
    _ = _ := conv
    _ ≤ 2/(D:ℚ)*((1/2:ℚ)^k0/(1-1/2)) := mul_le_mul_of_nonneg_left sumA (by positivity)
    _ = 4/((2:ℚ)^k0*D) := by
      rw [div_pow,one_pow]
      norm_num
      ring
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hm) maxQ

/- Uniform mixed-root tail bound above a chosen threshold.  The first L
odd-exponent layers contribute at most 4/M apiece and all later layers
together at most 3/M. -/
theorem mixed_threshold (s : Finset ℕ) {M L : ℕ} (hm : 0< M) (cut : M≤257^(L+1))
    (repr : ∀p∈s,∃ k l : ℕ, 1≤ k ∧ 1≤ l ∧ p+1=2^k*257^l)
    (large : ∀p∈s,M≤ p+1) :
    ∑ p∈s,deficit p ≤ (4*(L:ℚ)+3)/(M:ℚ) := by
  classical
  let represents (p : ℕ) (z : ℕ×ℕ) : Prop := p∈s → 1≤ z.1 ∧ 1≤ z.2 ∧ p+1=2^z.1*257^z.2
  have ex (p : ℕ) : ∃ z : ℕ×ℕ, represents p z := by
    by_cases hp : p∈s
    · obtain ⟨k,l,hk,hl,eq⟩ := repr p hp
      exact ⟨(k,l),fun _ => ⟨hk,hl,eq⟩⟩
    · exact ⟨(0,0),fun h => (hp h).elim⟩
  choose f hf using ex
  let u := s.filter fun p => (f p).2≤ L
  have sub : u⊆s := filter_subset _ _
  have small_l (p : ℕ) (hp : p∈u) : (f p).2 ∈ Icc 1 L :=
    mem_Icc.mpr ⟨(hf p (sub hp)).2.1, (mem_filter.mp hp).2⟩
  have small : ∑ p∈u,deficit p ≤ (L:ℚ)*(4/(M:ℚ)) := by
    rw [← sum_fiberwise_of_maps_to small_l deficit]
    calc
      _ ≤ ∑ _l∈Icc 1 L, (4/(M:ℚ)) := by
        apply sum_le_sum
        intro l _
        apply layer_threshold _ (D:=257^l) (by positivity) hm
        · intro p hp
          obtain ⟨pu,eq⟩ := mem_filter.mp hp
          exact ⟨(f p).1,by simpa only [← eq] using (hf p (sub pu)).2.2⟩
        · exact fun p hp => large p (sub (mem_filter.mp hp).1)
      _ = _ := by simp
  have extra := mixed_sum_from (s\u) 1 (L+1) (by
    intro p hp
    obtain ⟨hs,hu⟩ := mem_sdiff.mp hp
    have e := hf p hs
    exact ⟨(f p).1,(f p).2,e.1,by
      by_contra! short
      exact hu (mem_filter.mpr ⟨hs,by omega⟩),e.2.2⟩)
  have cutQ : (M:ℚ)≤(257:ℚ)^(L+1) := by exact_mod_cast cut
  have high : ∑ p∈s\u, deficit p ≤ 3/(M:ℚ) := calc
    _ ≤ _ := extra
    _ = (257/128:ℚ)/(257:ℚ)^(L+1) := by
      rw [show (1/257:ℚ)^(L+1)=1/(257:ℚ)^(L+1) by rw [div_pow,one_pow]]
      norm_num
      ring
    _ ≤ 3/(257:ℚ)^(L+1) := div_le_div_of_nonneg_right (by norm_num) (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hm) cutQ
  have total := sum_sdiff sub (f:=deficit)
  calc
    ∑ p∈s,deficit p = (∑ p∈u,deficit p)+(∑ p∈s\u,deficit p) := by linarith
    _ ≤ (L:ℚ)*(4/M)+3/M := add_le_add small high
    _ = _ := by ring

/- A common bound for both Mersenne and mixed leaves beyond M. -/
theorem combined_threshold (s : Finset ℕ) {M L : ℕ} (hm : 0< M)
    (cut : M≤257^(L+1)) (room : 4*L+7 < M) (low : ∀p∈s,2≤ p)
    (large : ∀p∈s,M≤ p+1)
    (repr : ∀p∈s,(∃ k : ℕ, p+1=2^k) ∨ (∃k l : ℕ,1≤ k ∧ 1≤ l ∧ p+1=2^k*257^l)) :
    ∏ p∈s,beta p ≤ (M:ℚ)/((M:ℚ)-4*(L:ℚ)-7) := by
  classical
  let u := s.filter fun p => ∃k : ℕ, p+1=2^k
  have sub : u⊆s := filter_subset _ _
  have pure := layer_threshold u (D:=1) (by decide) hm (by
    intro p hp
    obtain ⟨k,e⟩ := (mem_filter.mp hp).2
    exact ⟨k,by simpa using e⟩) (fun p hp => large p (sub hp))
  have mixed := mixed_threshold (s\u) hm cut (by
    intro p hp
    obtain ⟨hs,hu⟩ := mem_sdiff.mp hp
    rcases repr p hs with yes|yes
    · exact (hu (mem_filter.mpr ⟨hs,yes⟩)).elim
    · exact yes) (fun p hp => large p (mem_sdiff.mp hp).1)
  have eqn := sum_sdiff sub (f:=deficit)
  have w : (4:ℚ)*L+7< M := by exact_mod_cast room
  have pos : (0:ℚ)< M := by exact_mod_cast hm
  have mass : ∑ p∈s,deficit p ≤ (4*(L:ℚ)+7)/(M:ℚ) := by
    rw [show (4*(L:ℚ)+7)/(M:ℚ) = (4*(L:ℚ)+3)/M+4/M by ring]
    rw [← eqn]
    exact add_le_add mixed pure
  have r := product_bound s low (b:=(4*(L:ℚ)+7)/(M:ℚ)) (by
    apply (div_lt_iff₀ pos).mpr
    simpa using w) mass
  refine r.trans_eq ?_
  have den : (M:ℚ)-4*(L:ℚ)-7 ≠ 0 := by linarith
  have den' : 1-((4:ℚ)*L+7)/M ≠ 0 := sub_ne_zero.mpr (ne_of_gt (a:=1) (by
    apply (div_lt_iff₀ pos).mpr
    simpa using w))
  apply (div_eq_div_iff den' den).mpr
  field_simp [pos.ne']
  ring

end OMA.Weight257Roots

namespace OMA.Weight257Strong
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
abbrev A (p : ℕ) : ℚ := 1+1/(p:ℚ)
abbrev B (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)

structure Rules (P : Finset ℕ) : Prop where
  prime : ∀p∈P,p.Prime
  outside : 257∉P
  child : ∀{p c}, p∈P → c.Prime → c≠2 → c≠257 → c∣ p+1 → c∈P
  same : ∀{p q c}, p∈P → q∈P → c.Prime → c≠2 → c≠257 → c∣ p+1 → c∣ q+1 → p=q
  square : ∀{p c}, p∈P → c.Prime → c≠2 → c≠257 → ¬c*c∣ p+1
  three : ∀{p}, p∈P → 3∣ p+1 → p=5
  light : ∀ S ⊆ P, (∏p∈S,A p)<2

end OMA.Weight257Strong

namespace OMA.Weight257Window
open Finset Weight257Strong
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

set_option maxRecDepth 12000 in
def mass (S : Finset ℕ) : ℚ := ∏p∈S,A p

set_option maxRecDepth 12000 in
structure Known (X S O : Finset ℕ) : Prop where
  sub : S⊆X
  openChild : ∀ {p c : ℕ},p∈X\S → c∈S → c∣ p+1 → c∈O

set_option maxRecDepth 12000 in
structure Model (X : Finset ℕ) (lo hi : ℚ) : Prop where
  rules : Rules X
  odd : ∀p∈X,p≠2
  low : lo ≤ mass X
  high : ∀S⊆X,mass S< hi

set_option maxRecDepth 12000 in
theorem extend {X S O : Finset ℕ} {p : ℕ} (pr : Rules X) (odd : ∀p∈X,p≠2)
    (h : Known X S O) (hp : p∈X\S) :
    Known X (insert p S) (insert p (O.filter fun d => ¬d∣ p+1)) := by
  refine ⟨insert_subset_iff.mpr ⟨(mem_sdiff.mp hp).1,h.sub⟩,?_⟩
  intro q c hq hc edge
  obtain ⟨qx,out⟩ := mem_sdiff.mp hq
  rcases mem_insert.mp hc with rfl | old
  · exact mem_insert_self _ _
  · have qnp : q≠p := fun eq => out (eq ▸ mem_insert_self _ _)
    have qns : q∉S := fun qs => out (mem_insert_of_mem qs)
    have cx := h.sub old
    refine mem_insert_of_mem (mem_filter.mpr ⟨h.openChild (mem_sdiff.mpr ⟨qx,qns⟩) old edge,?_⟩)
    exact fun opposite => qnp (pr.same qx (mem_sdiff.mp hp).1 (pr.prime c cx) (odd c cx)
      (fun e => pr.outside (e ▸ cx)) edge opposite)

set_option maxRecDepth 12000 in
theorem uniform_cap {X S O : Finset ℕ} {M L : ℕ} (pr : Rules X) (odd : ∀p∈X,p≠2)
    (known : Known X S O) (cut : M≤257^(L+1)) (room : 4*L+7< M)
    (large : ∀p∈X\S,M≤ p) :
    mass X ≤ mass S * ((M:ℚ)/((M:ℚ)-4*(L:ℚ)-7)) * (B M)^O.card := by
  classical
  let R := X\S
  obtain ⟨g,hg⟩ := exists_child ({257}:Finset ℕ)
  have xmem {p : ℕ} (h : p∈R) : p∈X := (mem_sdiff.mp h).1
  have neu {p : ℕ} (h : g p∈R) : g p≠1 := by
    intro eq
    have hpr := pr.prime _ (xmem h)
    exact Nat.not_prime_one (eq ▸ hpr)
  have gpX {p : ℕ} (h : p∈R) (ne : g p≠1) : g p∈X := by
    obtain ⟨prime,n2,nz⟩ := (hg p).2.2.1 ne
    exact pr.child (xmem h) prime n2 (by simpa only [Finset.mem_singleton] using nz) (hg p).1
  have path := path_bound g B R.card R rfl (fun p hp => (pr.prime p (xmem hp)).pos)
    (fun p hp gp => by
      obtain ⟨prime,n2,_⟩ := (hg p).2.2.1 (neu gp)
      have := two_mul_le prime n2 (pr.prime p (xmem hp)) (odd p (xmem hp)) (hg p).1
      have := prime.two_le
      omega)
    (fun p hp q hq gp eq => by
      obtain ⟨prime,n2,nz⟩ := (hg p).2.2.1 (neu gp)
      exact pr.same (xmem hp) (xmem hq) prime n2 (by simpa only [mem_singleton] using nz)
        (hg p).1 (eq ▸ (hg q).1))
    (fun p hp => one_add_le_B (pr.prime p (xmem hp)).two_le)
    (fun p hp gp => by
      obtain ⟨prime,n2,_⟩ := (hg p).2.2.1 (neu gp)
      exact B_step prime.two_le (two_mul_le prime n2 (pr.prime p (xmem hp)) (odd p (xmem hp)) (hg p).1))
  let T := R.filter fun p => g p∉R
  let U := T.filter fun p => g p=1
  let V := T.filter fun p => ¬g p=1
  have ur {p : ℕ} (hp : p∈U) : p∈R := (mem_filter.mp (mem_filter.mp hp).1).1
  have vr {p : ℕ} (hp : p∈V) : p∈R := (mem_filter.mp (mem_filter.mp hp).1).1
  have vp {p : ℕ} (hp : p∈V) : g p∈O := by
    have notR : g p∉R := (mem_filter.mp (mem_filter.mp hp).1).2
    have gx := gpX (vr hp) (mem_filter.mp hp).2
    have gs : g p∈S := by
      by_contra n
      exact notR (mem_sdiff.mpr ⟨gx,n⟩)
    exact known.openChild (vr hp) gs (hg p).1
  have card : V.card ≤ O.card := card_le_card_of_injOn g (fun _ hp => vp hp) (by
    intro p hp q hq eq
    obtain ⟨prime,n2,nz⟩ := (hg p).2.2.1 (mem_filter.mp hp).2
    exact pr.same (xmem (vr hp)) (xmem (vr hq)) prime n2 (by simpa only [mem_singleton] using nz)
      (hg p).1 (eq ▸ (hg q).1))
  have small := OMA.Weight257Roots.combined_threshold U (by omega : 0< M) cut room
    (fun p hp => (pr.prime p (xmem (ur hp))).two_le)
    (fun p hp => by have := large p (ur hp);omega)
    (fun p hp => by
      by_cases pure : ∃k,p+1=2^k
      · exact Or.inl pure
      · exact Or.inr (zleaf_form (by decide : Nat.Prime 257) (by decide)
          (pr.prime p (xmem (ur hp))) (odd p (xmem (ur hp))) ((hg p).2.1 (mem_filter.mp hp).2) pure))
  have Bpos {p : ℕ} (hp : 2≤ p) : 1≤ B p := by
    exact (le_add_of_nonneg_right (by positivity : (0:ℚ)≤1/(p:ℚ))).trans (one_add_le_B hp)
  have rest : (∏p∈V,B p) ≤ (B M)^O.card := calc
    _ ≤ ∏_p∈V,B M := prod_le_prod
      (fun p hp => (zero_le_one.trans (Bpos (pr.prime p (xmem (vr hp))).two_le)))
      (fun p hp => B_anti (by omega) (large p (vr hp)))
    _ = (B M)^V.card := prod_const _
    _ ≤ _ := pow_le_pow_right₀ (Bpos (by omega)) card
  have split : (∏p∈U,B p)*(∏p∈V,B p) = ∏p∈T,B p := prod_filter_mul_prod_filter_not T _ _
  have base : mass R * mass S = mass X := prod_sdiff known.sub
  rw [←base, mul_comm (mass R),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg (fun p _ => by unfold A; positivity))
  apply path.trans
  rw [←split]
  have qroom : (4:ℚ)*L+7< M := by exact_mod_cast room
  have mpos : (0:ℚ) < (M:ℚ)-4*(L:ℚ)-7 := by linarith
  exact mul_le_mul small rest (prod_nonneg (fun p hp => zero_le_one.trans (Bpos (pr.prime p (xmem (vr hp))).two_le)))
    (div_nonneg (Nat.cast_nonneg _) mpos.le)

end OMA.Weight257Window

/-  The least unexamined source prime has only already known ordinary
prime factors in its successor, each with multiplicity one. -/
namespace OMA.Weight257Window
open Finset Weight257Strong
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_mul_le)

set_option maxRecDepth 10000 in
theorem first_shape {X S O : Finset ℕ} {p : ℕ} (r : Rules X) (odd : ∀p∈X,p≠2)
    (state : Known X S O) (hp : p∈X\S) (first : ∀q∈X\S,p≤ q) :
    ∃ T⊆O, ∃k l : ℕ, 1≤ k ∧ p+1=2^k*257^l*(∏c∈T,c) := by
  let n := p+1
  let T := (n.primeFactors.erase 2).erase 257
  have npos : n≠0 := by simp [n]
  have tt {c : ℕ} (hc : c∈T) : c.Prime ∧ c∣ n ∧ c≠2 ∧ c≠257 := by
    obtain ⟨nz,hc⟩ := mem_erase.mp hc
    obtain ⟨nt,hf⟩ := mem_erase.mp hc
    exact ⟨(Nat.mem_primeFactors.mp hf).1,(Nat.mem_primeFactors.mp hf).2.1,nt,nz⟩
  have cover : T⊆O := by
    intro c hc
    obtain ⟨pc,edge,n2,nz⟩ := tt hc
    have cx := r.child (mem_sdiff.mp hp).1 pc n2 nz edge
    have bound := two_mul_le pc n2 (r.prime p (mem_sdiff.mp hp).1) (odd p (mem_sdiff.mp hp).1) edge
    have cs : c∈S := by
      by_contra outside
      have h := first c (mem_sdiff.mpr ⟨cx,outside⟩)
      have := pc.two_le
      omega
    exact state.openChild hp cs edge
  have power {c : ℕ} (hc : c∈T) : n.factorization c=1 := by
    obtain ⟨prime,ed,n2,nz⟩ := tt hc
    have pos := prime.factorization_pos_of_dvd npos ed
    have no := r.square (mem_sdiff.mp hp).1 prime n2 nz
    have small : ¬2≤ n.factorization c := fun le => no (by
      simpa only [pow_two] using (prime.pow_dvd_iff_le_factorization npos).mpr le)
    omega
  let J := insert 2 (insert 257 T)
  have included : n.primeFactors⊆J := by
    intro q hq
    by_cases q2 : q=2
    · simp [J,q2]
    by_cases qz : q=257
    · simp [J,qz]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨qz,mem_erase.mpr ⟨q2,hq⟩⟩))
  have full := prod_subset (f:=fun c : ℕ => c^(n.factorization c)) included (by
    intro c _ missed
    have z : n.factorization c=0 := by
      by_contra h
      apply missed
      exact (by simpa only [Nat.support_factorization] using Finsupp.mem_support_iff.mpr h)
    simp [z])
  have a2 : 2∉insert 257 T := by simp [T]
  have az : 257∉T := by simp [T]
  have reduced : (∏c∈T,c^(n.factorization c))=∏c∈T,c := prod_congr rfl (fun c hc => by rw [power hc,pow_one])
  have dv : 2∣ n := by
    rcases (r.prime p (mem_sdiff.mp hp).1).eq_two_or_odd with p2|podd
    · exact (odd p (mem_sdiff.mp hp).1 p2).elim
    · dsimp [n]; omega
  refine ⟨T,cover,n.factorization 2,n.factorization 257,Nat.prime_two.factorization_pos_of_dvd npos dv,?_⟩
  change n=_
  calc
    n = ∏c∈n.primeFactors,c^(n.factorization c) := Nat.prod_primeFactors_pow_factorization npos
    _ = ∏c∈J,c^(n.factorization c) := full
    _ = _ := by dsimp only [J]; rw [prod_insert a2,prod_insert az,reduced,mul_assoc]

/- Subset products up to the supplied bound, pruned before multiplication. -/
set_option maxRecDepth 10000 in
def products : List ℕ → ℕ → List ℕ
 | [],_ => [1]
 | c::cs,h => products cs h ++ if c=0 ∨ h< c then [] else (products cs (h/c)).map (c*·)

set_option maxRecDepth 10000 in
theorem products_cover (O : List ℕ) (T : Finset ℕ) (h : ℕ) (sub : T⊆O.toFinset)
    (positive : ∀c∈T,0< c) (bound : (∏c∈T,c)≤ h) : (∏c∈T,c)∈products O h := by
  induction O generalizing T h with
  | nil =>
    have e : T=∅ := Finset.subset_empty.mp (by simpa using sub)
    simp [e,products]
  | cons c os ih =>
    by_cases hc : c∈T
    · have co := positive c hc
      have split := mul_prod_erase T (fun z : ℕ => z) hc
      have large : c≤ h := by
        have hp : 0 < ∏z∈T.erase c,z := prod_pos fun q hq => positive q (mem_of_mem_erase hq)
        have ge := Nat.mul_le_mul_left c (show 1≤∏z∈T.erase c,z by omega)
        simpa only [Nat.mul_one] using ge.trans (split.trans_le bound)
      have subset : T.erase c⊆os.toFinset := by
        intro q hq
        have v := sub (mem_of_mem_erase hq)
        rw [List.toFinset_cons] at v
        exact (mem_insert.mp v).resolve_left (ne_of_mem_erase hq)
      have bnd : (∏z∈T.erase c,z)≤ h/c := (Nat.le_div_iff_mul_le co).mpr (by simpa [mul_comm] using split.trans_le bound)
      have child := ih (T.erase c) (h/c) subset (fun q hq => positive q (mem_of_mem_erase hq)) bnd
      apply List.mem_append_right
      rw [if_neg (show ¬(c=0 ∨ h< c) by omega)]
      exact List.mem_map.mpr ⟨_,child,split⟩
    · apply List.mem_append_left
      apply ih _ _ _ positive bound
      intro q hq
      have v := sub hq
      rw [List.toFinset_cons] at v
      exact (mem_insert.mp v).resolve_left (fun eq => hc (eq ▸ hq))

end OMA.Weight257Window

/-  A bounded divisor catalogue for the least unexamined source prime. -/
namespace OMA.Weight257Window
open Finset Weight257Strong

set_option maxRecDepth 12000 in
def doubles (h : ℕ) : ℕ → ℕ → List ℕ
 | 0,_ => []
 | fuel+1,n => if n≤ h then n :: doubles h fuel (2*n) else []

set_option maxRecDepth 12000 in
def smooth (h kfuel : ℕ) : ℕ → ℕ → List ℕ
 | 0,_ => []
 | zfuel+1,n => if 2*n≤ h then doubles h kfuel (2*n) ++ smooth h kfuel zfuel (257*n) else []

set_option maxRecDepth 12000 in
theorem doubles_cover {h n k fuel : ℕ} (steps : k< fuel) (bound : n*2^k≤ h) :
    n*2^k∈doubles h fuel n := by
  induction fuel generalizing n k with
  | zero => omega
  | succ f ih =>
    have base : n≤ h := (Nat.le_mul_of_pos_right n (by positivity : 0<2^k)).trans bound
    rw [doubles,if_pos base]
    cases k with
    | zero => simp
    | succ k =>
      have eq : n*2^(k+1)=(2*n)*2^k := by rw [pow_succ]; ring
      rw [eq] at bound ⊢
      exact List.mem_cons_of_mem _ (ih (by omega) bound)

set_option maxRecDepth 12000 in
theorem smooth_cover {h n l k zfuel kfuel : ℕ} (zs : l< zfuel) (ks : k< kfuel)
    (bound : n*257^l*2^(k+1)≤ h) : n*257^l*2^(k+1)∈smooth h kfuel zfuel n := by
  induction zfuel generalizing n l with
  | zero => omega
  | succ f ih =>
    have e : 2*n*(257^l*2^k)=n*257^l*2^(k+1) := by rw [pow_succ]; ring
    have base : 2*n≤ h := (Nat.le_mul_of_pos_right (2*n) (by positivity : 0<257^l*2^k)).trans (e.trans_le bound)
    rw [smooth,if_pos base]
    cases l with
    | zero =>
      have eq : n*257^0*2^(k+1)=(2*n)*2^k := by rw [pow_succ]; ring
      rw [eq] at bound ⊢
      exact List.mem_append_left _ (doubles_cover ks bound)
    | succ l =>
      have eq : n*257^(l+1)*2^(k+1)=(257*n)*257^l*2^(k+1) := by rw [pow_succ 257]; ring
      rw [eq] at bound ⊢
      exact List.mem_append_right _ (ih (by omega) bound)

set_option maxRecDepth 12000 in
def catalog (O : List ℕ) (m h : ℕ) : List ℕ :=
  (products O (h/2)).flatMap fun d => ((smooth h 48 8 d).filter (fun n => m< n)).map (·-1)

set_option maxRecDepth 12000 in
theorem catalog_cover {X S : Finset ℕ} {O : List ℕ} {p m h : ℕ}
    (r : Rules X) (odd : ∀p∈X,p≠2) (state : Known X S O.toFinset)
    (hp : p∈X\S) (first : ∀q∈X\S,p≤ q) (lower : m≤ p) (upper : p< h)
    (pow2 : h<2^48) (_pow257 : h<257^8) : p∈catalog O m h := by
  obtain ⟨T,sub,k,l,kpos,eq⟩ := first_shape r odd state hp first
  obtain ⟨b,rfl⟩ : ∃b,k=b+1 := ⟨k-1,by omega⟩
  let d := ∏c∈T,c
  have dp : 0< d := prod_pos fun c hc => by
    by_contra! no
    have z : c=0 := by omega
    have zero : d=0 := by exact prod_eq_zero hc z
    dsimp only [d] at zero
    rw [zero,mul_zero] at eq
    omega
  have bound : d*257^l*2^(b+1)≤ h := by
    calc d*257^l*2^(b+1) = p+1 := by rw [eq]; dsimp only [d]; ring
         _ ≤ h := upper
  have kp : 0 < 2^b := by positivity
  have lp : 0 < 257^l := by positivity
  have twoD : d*2≤ h := by
    have q := Nat.le_mul_of_pos_right (d*2) (by positivity : 0<257^l*2^b)
    calc _ ≤ (d*2)*(257^l*2^b) := q
         _ = d*257^l*2^(b+1) := by rw [pow_succ]; ring
         _ ≤ h := bound
  have dlo : d≤ h/2 := (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr twoD
  have posT (c : ℕ) (hc : c∈T) : 0< c := by
    by_contra! no
    have z : c=0 := by omega
    have nz : d=0 := prod_eq_zero hc z
    omega
  have enough2 : b<48 := by
    by_contra! far
    have p2 := Nat.pow_le_pow_right (by decide : 0<2) far
    rw [pow_succ] at bound
    have m := Nat.le_mul_of_pos_left (2^b*2) (Nat.mul_pos dp lp)
    omega
  have enough257 : l<8 := by
    by_contra! far
    have p2 := Nat.pow_le_pow_right (by decide : 0<257) far
    have m := Nat.le_mul_of_pos_left (257^l) dp
    have m' := Nat.le_mul_of_pos_right (d*257^l) (by positivity : 0<2^(b+1))
    omega
  have form : d*257^l*2^(b+1)=p+1 := by rw [eq]; dsimp only [d]; ring
  apply List.mem_flatMap.mpr
  refine ⟨d,products_cover O T (h/2) sub posT dlo,?_⟩
  apply List.mem_map.mpr
  refine ⟨p+1,List.mem_filter.mpr ⟨?_,by simpa using lower⟩,by omega⟩
  exact form ▸ smooth_cover enough257 enough2 bound

set_option maxRecDepth 12000 in
def Valid (opts : List ℕ) (q w : ℕ) : Prop := q∈opts ∨ q≤1 ∨
  (q≠5 ∧ 3∣ q+1) ∨ (1< w ∧ w< q ∧ w∣ q)
set_option maxRecDepth 12000 in
instance (opts q w) : Decidable (Valid opts q w) := by unfold Valid; infer_instance

set_option maxRecDepth 12000 in
def rows (opts : List ℕ) : List ℕ → List ℕ → Bool
 | [],_ => true
 | _::_,[] => false
 | q::qs,w::ws => decide (Valid opts q w) && rows opts qs ws

set_option maxRecDepth 12000 in
theorem allowed {X : Finset ℕ} (r : Rules X) {p : ℕ} {qs opts ws : List ℕ}
    (hp : p∈X) (member : p∈qs) (table : rows opts qs ws=true) : p∈opts := by
  induction qs generalizing ws with
  | nil => simp at member
  | cons q qs ih =>
    cases ws with
    | nil => simp [rows] at table
    | cons w ws =>
      simp only [rows,Bool.and_eq_true,decide_eq_true_eq] at table
      rcases List.mem_cons.mp member with rfl|later
      · rcases table.1 with good|low|⟨n5,dv⟩|⟨one,lt,dv⟩
        · exact good
        · have := (r.prime p hp).two_le; omega
        · exact (n5 (r.three hp dv)).elim
        · rcases (Nat.dvd_prime (r.prime p hp)).mp dv with eq|eq <;> omega
      · exact ih later table.2

end OMA.Weight257Window

/-  Soundness of a finite tree of ordered least-prime choices. The
certificate needs just an interval, tail layer, proper divisors and children. -/
namespace OMA.Weight257Window
open Finset Weight257Strong

set_option maxRecDepth 12000 in
inductive Tree where
  | step (m h l : ℕ) (witnesses : List ℕ) (children : List (ℕ×Tree))

set_option maxRecDepth 12000 in
def Bounds (lo hi : ℚ) (S O : List ℕ) (f m h l : ℕ) : Prop :=
  (m ≤ f ∨ (1 < m ∧ hi ≤ A (m-1)*mass S.toFinset)) ∧ h ≤ 257^(l+1) ∧ 4*l+7 < h ∧
  h < 2^48 ∧ h < 257^8 ∧ mass S.toFinset*((h:ℚ)/((h:ℚ)-4*(l:ℚ)-7))*(B h)^O.toFinset.card < lo
set_option maxRecDepth 12000 in
instance (lo hi S O f m h l) : Decidable (Bounds lo hi S O f m h l) := by unfold Bounds;infer_instance

set_option maxRecDepth 12000 in
def validate (lo hi : ℚ) : ℕ → List ℕ → List ℕ → ℕ → Tree → Bool
 | 0,_,_,_,_ => false
 | fuel+1,S,O,f,.step m h l ws next =>
   decide (Bounds lo hi S O f m h l) &&
     (decide (h ≤ m) || rows (next.map Prod.fst) (catalog O m h) ws) &&
     next.all (fun z => validate lo hi fuel (z.1::S) (z.1::O.filter (fun q => ¬q ∣ z.1+1)) (z.1+1) z.2)

set_option maxRecDepth 12000 in
private theorem min_lower {X S : Finset ℕ} {m p : ℕ} {hi : ℚ}
    (upper : ∀A⊆X,mass A < hi) (sub : S⊆X) (pr : ∀q∈X,q.Prime) (hp : p∈X\S)
    (pos : 1 < m) (cal : hi ≤ A (m-1)*mass S) : m ≤ p := by
  obtain ⟨px,ns⟩ := mem_sdiff.mp hp
  by_contra! smaller
  have ppos : (0:ℚ) < p := by exact_mod_cast (pr p px).pos
  have mpos : (0:ℚ) < (m-1:ℕ) := by exact_mod_cast (show 0 < m-1 by omega)
  have ord : (p:ℚ) ≤ (m-1:ℕ) := by exact_mod_cast (show p ≤ m-1 by omega)
  have anti : A (m-1) ≤ A p := by
    have v : (1:ℚ)/(m-1:ℕ) ≤ 1/(p:ℚ) := (div_le_div_iff₀ mpos ppos).mpr (by simpa using ord)
    unfold A
    linarith
  have posS : 0 ≤ mass S := prod_nonneg fun p _ => by unfold A; positivity
  have ru := upper (insert p S) (insert_subset_iff.mpr ⟨px,sub⟩)
  have eq : mass (insert p S)=A p*mass S := prod_insert ns
  rw [eq] at ru
  exact (not_le_of_gt ru) (cal.trans (mul_le_mul_of_nonneg_right anti posS))

set_option maxRecDepth 12000 in
theorem sound {X : Finset ℕ} {lo hi : ℚ} (model : Model X lo hi) (fuel : ℕ)
    (S O : List ℕ) (f : ℕ) (t : Tree) (state : Known X S.toFinset O.toFinset)
    (after : ∀q∈X\S.toFinset,f ≤ q) (checked : validate lo hi fuel S O f t=true) : False := by
  induction fuel generalizing S O f t with
  | zero => simp [validate] at checked
  | succ n ih =>
    obtain ⟨m,h,l,ws,children⟩ := t
    simp only [validate,Bool.and_eq_true,decide_eq_true_eq] at checked
    obtain ⟨⟨numeric,census⟩,verified⟩ := checked
    obtain ⟨mBound,cut,room,p2,p257,limit⟩ := numeric
    have existsNext : ∃q∈X\S.toFinset,q < h := by
      by_contra! large
      exact (not_lt_of_ge model.low) ((uniform_cap model.rules model.odd state cut room large).trans_lt limit)
    obtain ⟨q,qr,qh⟩ := existsNext
    let R := X\S.toFinset
    let p := R.min' ⟨q,qr⟩
    have pr : p∈R := R.min'_mem _
    have first (y : ℕ) (hy : y∈R) : p ≤ y := R.min'_le _ hy
    have ph : p < h := (first q qr).trans_lt qh
    have pm : m ≤ p := mBound.elim (fun mf => mf.trans (after p pr))
      (fun weight => min_lower model.high state.sub model.rules.prime pr weight.1 weight.2)
    have ch : h ≤ m ∨ rows (children.map Prod.fst) (catalog O m h) ws=true := by simpa using census
    have pass := ch.resolve_left (by omega)
    have member := allowed model.rules (mem_sdiff.mp pr).1
      (catalog_cover model.rules model.odd state pr first pm ph p2 p257) pass
    obtain ⟨⟨v,child⟩,hr,eq⟩ := List.mem_map.mp member
    dsimp only at eq
    subst v
    have level := List.all_eq_true.mp verified (p,child) hr
    have nextState := extend model.rules model.odd state pr
    have sets : (p::O.filter (fun z => ¬z ∣ p+1)).toFinset = insert p (O.toFinset.filter fun z => ¬z ∣ p+1) := by
      ext x
      simp
    apply ih (p::S) (p::O.filter (fun z => ¬z ∣ p+1)) (p+1) child _ _ level
    · simpa only [sets,List.toFinset_cons] using nextState
    · intro y hy
      rw [List.toFinset_cons] at hy
      obtain ⟨x,ns⟩ := mem_sdiff.mp hy
      have np : y≠p := fun eq => ns (eq ▸ mem_insert_self _ _)
      have yR : y∈R := mem_sdiff.mpr ⟨x,fun ys => ns (mem_insert_of_mem ys)⟩
      have le := first y yR
      omega

end OMA.Weight257Window

namespace OMA.Weight257.Allocations607

def blocks : Finset (ℕ×ℕ) := {(0,1),(10,607),(8,223),(5,31),
  (18,607*223),(15,607*31),(13,223*31),(23,4196191)}

def anchor (w : ℕ×ℕ) : ℚ := (2 : ℚ)^w.1 / w.2

def width : ℚ := 4196191 / 4194304

def phase (j : ℕ) : ℚ := (257 : ℚ)^j / 2^(257^j : ℕ).log2

def Fits (j : ℕ) (w : ℕ×ℕ) : Prop :=
  w∈blocks ∧ anchor w < phase j ∧ phase j < width * anchor w

private theorem numerator_lt {b c t : ℕ} {X : Finset ℕ} (hc : 0<c)
    (pos : ∀p∈X,0<p) (h : (b+1)*c*(∏p∈X,(p+1))=t*(∏p∈X,p)) : b*c<t := by
  have hp : 0<∏p∈X,p := Finset.prod_pos pos
  have hle : (∏p∈X,p)≤∏p∈X,(p+1) := Finset.prod_le_prod' (fun p _ => Nat.le_succ p)
  have strict : b*c*(∏p∈X,p)<t*(∏p∈X,p) := calc
    _ < (b+1)*c*(∏p∈X,p) :=
      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self b) hc) hp
    _ ≤ (b+1)*c*(∏p∈X,(p+1)) := Nat.mul_le_mul_left _ hle
    _ = _ := h
  exact Nat.lt_of_mul_lt_mul_right strict

/-- The two raw equations put the same phase strictly between the endpoints of a narrow
interval allocated to w. Its common relative width is 4196191/4194304. -/
theorem of_balances {j e a : ℕ} {U V : Finset ℕ} {w : ℕ×ℕ}
    (da : (257^j : ℕ).log2 ≤ a) (je : j≤e) (wm : w∈blocks)
    (up : ∀p∈U,0<p) (vp : ∀p∈V,0<p)
    (binary : (2^a+1)*2^w.1*(∏p∈U,(p+1))=
      2^(a-(257^j : ℕ).log2)*257^j*w.2*(∏p∈U,p))
    (odd : (257^e+1)*2^(23-w.1)*(∏p∈V,(p+1))=
      2^((257^j : ℕ).log2+1)*257^(e-j)*(4196191/w.2)*(∏p∈V,p)) : Fits j w := by
  let d := (257^j : ℕ).log2
  change d ≤ a at da
  have row : ∀z∈blocks, z.1≤23 ∧ 0<z.2 ∧ z.2∣4196191 := by decide +kernel
  obtain ⟨wh,wp,wd⟩ := row w wm
  have hb := numerator_lt (by positivity) up binary
  have hc := numerator_lt (by positivity) vp odd
  have one : 2^d*2^w.1 < 257^j*w.2 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^(a-d))
    calc
      _ = 2^a*2^w.1 := by rw [←mul_assoc,←pow_add,Nat.sub_add_cancel da]
      _ < 2^(a-d)*257^j*w.2 := hb
      _ = _ := by rw [mul_assoc]
  have two : 257^j*2^(23-w.1) < 2^(d+1)*(4196191/w.2) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=257^(e-j))
    calc
      _ = 257^e*2^(23-w.1) := by rw [←mul_assoc,←pow_add,Nat.sub_add_cancel je]
      _ < 2^(d+1)*257^(e-j)*(4196191/w.2) := hc
      _ = _ := by ring
  have lo : (2 : ℚ)^d*2^w.1 < 257^j*(w.2:ℚ) := by exact_mod_cast one
  have hi : (257 : ℚ)^j*2^(23-w.1) < 2^(d+1)*((4196191/w.2 : ℕ):ℚ) := by exact_mod_cast two
  have pow23 : (2 : ℚ)^(23-w.1)*2^w.1 = 2^23 := by rw [←pow_add,Nat.sub_add_cancel wh]
  have divD : ((4196191/w.2 : ℕ):ℚ)*(w.2:ℚ)=4196191 := by exact_mod_cast Nat.div_mul_cancel wd
  have wpos : (0 : ℚ) < w.2 := by exact_mod_cast wp
  have hip : (257:ℚ)^j*(w.2:ℚ)*2^23 < (2:ℚ)^d*2^w.1*(2*4196191) := calc
    _ = ((257:ℚ)^j*2^(23-w.1))*((w.2:ℚ)*2^w.1) := by rw [←pow23]; ring
    _ < ((2:ℚ)^(d+1)*((4196191/w.2:ℕ):ℚ))*((w.2:ℚ)*2^w.1) :=
      mul_lt_mul_of_pos_right hi (by positivity)
    _ = (2:ℚ)^d*2^w.1*(2*(((4196191/w.2:ℕ):ℚ)*w.2)) := by rw [pow_succ]; ring
    _ = _ := by rw [divD]
  refine ⟨wm, ?_, ?_⟩
  · change (2:ℚ)^w.1/w.2 < 257^j/2^d
    exact (div_lt_div_iff₀ wpos (by positivity)).2 (by linarith only [lo])
  · change (257:ℚ)^j/2^d < (4196191/4194304)*((2:ℚ)^w.1/w.2)
    field_simp
    norm_num at hip
    linarith only [hip]

end OMA.Weight257.Allocations607

namespace OMA.Weight257.Allocations607

def growth (j : ℕ) : ℚ := (257/256 : ℚ)^j

def level (j : ℕ) : ℕ := (257^j : ℕ).log2 - 8*j

theorem growth_mono {j k : ℕ} (le : j≤k) : growth j≤growth k :=
  pow_le_pow_right₀ (by norm_num) le

theorem phase_bounds (j : ℕ) : 1≤phase j ∧ phase j<2 := by
  have lo : (2:ℕ)^(257^j : ℕ).log2 ≤ 257^j := (Nat.le_log2 (by positivity)).mp le_rfl
  have up : (257:ℕ)^j < 2^((257^j : ℕ).log2+1) := Nat.lt_log2_self
  rw [pow_succ] at up
  unfold phase
  constructor
  · apply (le_div_iff₀ (by positivity)).mpr
    rw [one_mul]
    exact_mod_cast lo
  · apply (div_lt_iff₀ (by positivity)).mpr
    rw [mul_comm]
    exact_mod_cast up

theorem phase_scale (j : ℕ) : phase j * 2^(level j)=growth j := by
  have bot : 8*j ≤ (257^j : ℕ).log2 := by
    apply (Nat.le_log2 (by positivity)).mpr
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have eq : (257^j : ℕ).log2=8*j+level j := by unfold level; omega
  unfold phase growth
  rw [eq,pow_add,pow_mul,div_pow]
  norm_num
  field_simp


end OMA.Weight257.Allocations607

namespace OMA.Weight257.Allocations607

private theorem level2000 {j : ℕ} (small : j≤2000) : level j≤11 := by
  have limit : growth 2000 < 4096 := by decide +kernel
  have hs := (growth_mono small).trans_lt limit
  rw [←phase_scale] at hs
  have lb := mul_le_mul_of_nonneg_right (phase_bounds j).1 (by positivity : (0:ℚ)≤2^(level j))
  rw [one_mul] at lb
  by_contra! big
  have hb : (2:ℚ)^12 ≤ 2^(level j) := pow_le_pow_right₀ (by norm_num) big
  norm_num at hb
  linarith only [lb,hs,hb]

def choices2000 : Finset (ℕ×(ℕ×ℕ)) := {
  (1075,5,31), (1201,10,607), (1280,8,223), (1778,0,1)}

private def windows : List (ℕ×(ℕ×ℕ)×ℕ) := [
  (0,(0,1),1), (0,(10,607),135), (0,(8,223),36), (0,(5,31),9),
  (0,(18,135361),170), (0,(15,18817),143), (0,(13,6913),44), (0,(23,4196191),178),
  (1,(0,1),178), (1,(10,607),312), (1,(8,223),214), (1,(5,31),186),
  (1,(18,135361),348), (1,(15,18817),321), (1,(13,6913),222), (1,(23,4196191),356),
  (2,(0,1),356), (2,(10,607),490), (2,(8,223),391), (2,(5,31),364),
  (2,(18,135361),526), (2,(15,18817),498), (2,(13,6913),400), (2,(23,4196191),534),
  (3,(0,1),534), (3,(10,607),668), (3,(8,223),569), (3,(5,31),542),
  (3,(18,135361),703), (3,(15,18817),676), (3,(13,6913),577), (3,(23,4196191),712),
  (4,(0,1),712), (4,(10,607),846), (4,(8,223),747), (4,(5,31),720),
  (4,(18,135361),881), (4,(15,18817),854), (4,(13,6913),755), (4,(23,4196191),889),
  (5,(0,1),889), (5,(10,607),1024), (5,(8,223),925), (5,(5,31),898),
  (5,(18,135361),1059), (5,(15,18817),1032), (5,(13,6913),933), (5,(23,4196191),1067),
  (6,(0,1),1067), (6,(10,607),1201), (6,(8,223),1103), (6,(5,31),1075),
  (6,(18,135361),1237), (6,(15,18817),1210), (6,(13,6913),1111), (6,(23,4196191),1245),
  (7,(0,1),1245), (7,(10,607),1379), (7,(8,223),1280), (7,(5,31),1253),
  (7,(18,135361),1415), (7,(15,18817),1387), (7,(13,6913),1289), (7,(23,4196191),1423),
  (8,(0,1),1423), (8,(10,607),1557), (8,(8,223),1458), (8,(5,31),1431),
  (8,(18,135361),1592), (8,(15,18817),1565), (8,(13,6913),1466), (8,(23,4196191),1601),
  (9,(0,1),1601), (9,(10,607),1735), (9,(8,223),1636), (9,(5,31),1609),
  (9,(18,135361),1770), (9,(15,18817),1743), (9,(13,6913),1644), (9,(23,4196191),1778),
  (10,(0,1),1778), (10,(10,607),1913), (10,(8,223),1814), (10,(5,31),1787),
  (10,(18,135361),1948), (10,(15,18817),1921), (10,(13,6913),1822), (10,(23,4196191),1956),
  (11,(0,1),1956), (11,(10,607),2090), (11,(8,223),1992), (11,(5,31),1964),
  (11,(18,135361),2126), (11,(15,18817),2098), (11,(13,6913),2000), (11,(23,4196191),2134)]

private def lowerTest (b : ℕ) (w : ℕ×ℕ) (t : ℕ) : Prop :=
  257^t*w.2≤2^(b+w.1)*256^t

private def upperTest (b : ℕ) (w : ℕ×ℕ) (t : ℕ) : Prop :=
  2^(b+w.1)*4196191*256^t≤257^t*w.2*4194304

private instance (b t : ℕ) (w : ℕ×ℕ) : Decidable (lowerTest b w t) := by unfold lowerTest; infer_instance
private instance (b t : ℕ) (w : ℕ×ℕ) : Decidable (upperTest b w t) := by unfold upperTest; infer_instance

private theorem cover : ∀ b∈Finset.range 12, ∀w∈blocks,
    ∃ row∈windows, row.1=b ∧ row.2.1=w := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 640000 in
private theorem checked : ∀r∈windows,
    lowerTest r.1 r.2.1 (r.2.2-1) ∧ upperTest r.1 r.2.1 (r.2.2+1) ∧
    (r.2.2<1001 ∨ 2000<r.2.2 ∨ (r.2.2,r.2.1)∈choices2000 ∨ upperTest r.1 r.2.1 r.2.2) := by
  decide +kernel

private theorem below {b t : ℕ} {w : ℕ×ℕ} (pos : 0<w.2) (test : lowerTest b w t) :
    growth t≤(2:ℚ)^b * anchor w := by
  have den : (0:ℚ)<w.2 := by exact_mod_cast pos
  have quad : (0:ℚ)<256^t := by positivity
  unfold lowerTest at test
  rw [pow_add] at test
  have h : (257:ℚ)^t*w.2 ≤ 2^b*2^w.1*256^t := by exact_mod_cast test
  unfold growth anchor
  rw [div_pow,mul_div_assoc',div_le_div_iff₀ quad den]
  exact h

private theorem above {b t : ℕ} {w : ℕ×ℕ} (pos : 0<w.2) (test : upperTest b w t) :
    (2:ℚ)^b*(width*anchor w) ≤ growth t := by
  have den : (0:ℚ)<w.2 := by exact_mod_cast pos
  have quad : (0:ℚ)<256^t := by positivity
  unfold upperTest at test
  rw [pow_add] at test
  have h : (2:ℚ)^b*2^w.1*4196191*256^t ≤ 257^t*w.2*4194304 := by exact_mod_cast test
  unfold growth anchor width
  rw [div_pow]
  field_simp
  linarith only [h]

theorem allocations2000 {j : ℕ} {w : ℕ×ℕ} (lower : 1001≤j) (upper : j≤2000)
    (hw : Fits j w) : (j,w)∈choices2000 := by
  let b := level j
  have bl : b∈Finset.range 12 := Finset.mem_range.mpr (by have := level2000 upper; omega)
  obtain ⟨⟨z,v,c⟩,mem,rfl,rfl⟩ := cover b bl w hw.1
  obtain ⟨cl,cu,last⟩ := checked _ mem
  change lowerTest _ _ (c-1) at cl
  change upperTest _ _ (c+1) at cu
  change c<1001 ∨ 2000<c ∨ (c,_)∈choices2000 ∨ upperTest _ _ c at last
  have positive : ∀x∈blocks,0<x.2 := by decide +kernel
  have pv := positive _ hw.1
  have bp : (0:ℚ)<2^(level j) := by positivity
  have low := mul_lt_mul_of_pos_right hw.2.1 bp
  have high := mul_lt_mul_of_pos_right hw.2.2 bp
  rw [phase_scale] at low high
  have forced : j=c := by
    rcases lt_trichotomy j c with jl|eq|jg
    · have h := (growth_mono (by omega : j≤c-1)).trans (below pv cl)
      linarith only [low,h]
    · exact eq
    · have h := (above pv cu).trans (growth_mono (by omega : c+1≤j))
      linarith only [high,h]
  subst c
  rcases last with early|late|pair|outside
  · omega
  · omega
  · exact pair
  · have h := above pv outside
    linarith only [high,h]

end OMA.Weight257.Allocations607

namespace OMA.Weight257FiniteSource
open Finset
open OMA.Weight257Strong (A)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.Weight257Window (Model Known mass)


set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem factor_ratio {Y : Finset ℕ} {T K : ℕ} (pr : ∀p∈Y,p.Prime)
    (tp : 0<T) (eqn : (T+1)*(∏p∈Y,(p+1))=K*(∏p∈Y,p)) :
    mass Y * (((T:ℚ)+1)/(T:ℚ)) = (K:ℚ)/(T:ℚ) := by
  have numer := congrArg (Nat.cast : ℕ → ℚ) eqn
  push_cast at numer
  have pos : 0<∏p∈Y,(p:ℚ) := prod_pos fun p hp => by exact_mod_cast (pr p hp).pos
  have nz : (T:ℚ)≠0 := by exact_mod_cast tp.ne'
  have split : mass Y=(∏p∈Y,((p:ℚ)+1))/(∏p∈Y,(p:ℚ)) := by
    rw [←prod_div_distrib]
    apply prod_congr rfl
    intro p hp
    have pp : (p:ℚ)≠0 := by exact_mod_cast (pr p hp).ne_zero
    unfold A
    field_simp
  rw [split]
  field_simp [pos.ne',nz]
  linarith

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem window64 {Y : Finset ℕ} {T i k : ℕ} {g : ℚ}
    (pr : ∀p∈Y,p.Prime) (odd : ∀p∈Y,p≠2) (off : 257∉Y)
    (three : ∀p∈Y,¬3∣p+1 ∨ p=5)
    (large : 2^64≤T) (eqn : (T+1)*(∏p∈Y,(p+1))=2^i*257^k*(∏p∈Y,p))
    (scale : (↑(2^i*257^k : ℕ):ℚ)/(T:ℚ)=g) (g2 : g≤2) :
    Model Y (g*((2:ℚ)^64/(2^64+1))) g := by
  have tp : 0<T := lt_of_lt_of_le (by decide) large
  have castLarge : (18446744073709551616:ℚ)≤T := by exact_mod_cast large
  have tpos : (0:ℚ)<T := by exact_mod_cast tp
  have factor := (factor_ratio pr tp eqn).trans scale
  have fLo : (1:ℚ)<((T:ℚ)+1)/(T:ℚ) := by rw [lt_div_iff₀ tpos]; linarith
  have fHi : ((T:ℚ)+1)/(T:ℚ)≤(18446744073709551617/18446744073709551616:ℚ) := by
    rw [div_le_iff₀ tpos]
    linarith
  have pos : 0 < mass Y := prod_pos fun _ _ => by unfold A; positivity
  have low : g*((2:ℚ)^64/(2^64+1))≤ mass Y := by
    apply (mul_le_mul_iff_left₀ (by norm_num : (0:ℚ)<18446744073709551617/18446744073709551616)).mp
    rw [mul_assoc, show (2:ℚ)^64/(2^64+1)*(18446744073709551617/18446744073709551616)=1 by norm_num,
      mul_one, ←factor]
    exact mul_le_mul_of_nonneg_left fHi pos.le
  have high : ∀S⊆Y,mass S<g := by
    intro S sub
    have mono : mass S≤ mass Y := prod_le_prod_of_subset_of_one_le sub
      (fun _ _ => by unfold A; positivity)
      (fun p _ _ => by unfold A; linarith [show (0:ℚ)≤1/(p:ℚ) by positivity])
    refine mono.trans_lt ?_
    rw [←factor]
    simpa using mul_lt_mul_of_pos_left fLo pos
  have only : ∀c : ℕ, c.Prime → c∣2^i*257^k → c∈({2,257}:Finset ℕ) := by
    intro c hc hd
    rcases hc.dvd_mul.mp hd with h|h
    · simp [(Nat.prime_dvd_prime_iff_eq hc (by decide : Nat.Prime 2)).mp (hc.dvd_of_dvd_pow h)]
    · simp [(Nat.prime_dvd_prime_iff_eq hc (by decide : Nat.Prime 257)).mp (hc.dvd_of_dvd_pow h)]
  have eq2 : (2^0+1)*(T+1)*(∏p∈Y,(p+1))=2^(0+1)*(2^i*257^k)*(∏p∈Y,p) := by
    calc _ = 2*((T+1)*(∏p∈Y,(p+1))) := by ring
         _ = _ := by rw [eqn]; ring
  obtain ⟨ch,_,u,_,_,sq,_,_⟩ := facts (fun p hp => ⟨pr p hp,odd p hp⟩) only eq2
  exact ⟨⟨pr,off,
    fun {p c} hp hc h2 h257 hd => ch c hc h2 (by simp [h2,h257]) p hp hd,
    fun {p q c} hp hq hc h2 h257 hd hd' => u c hc h2 (by simp [h2,h257]) p hp q hq hd hd',
    fun {p c} hp hc h2 h257 => sq c hc h2 (by simp [h2,h257]) p hp,
    fun {p} hp h3 => (three p hp).resolve_left (by simpa using h3),
    fun S hS => (high S hS).trans_le g2⟩,odd,low,high⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
theorem odd_scale {e j d : ℕ} (je : j≤e) :
    (↑(2^(d+1)*257^(e-j) : ℕ):ℚ)/(↑(257^e : ℕ):ℚ)=(2:ℚ)^(d+1)/257^j := by
  push_cast
  have den : (257:ℚ)^e=(257:ℚ)^(e-j)*257^j := by rw [←pow_add,Nat.sub_add_cancel je]
  rw [den]
  field_simp

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
theorem dyadic_scale {a d j : ℕ} (da : d≤a) :
    (↑(2^(a-d)*257^j : ℕ):ℚ)/(↑(2^a : ℕ):ℚ)=(257:ℚ)^j/2^d := by
  push_cast
  have den : (2:ℚ)^a=(2:ℚ)^(a-d)*2^d := by rw [←pow_add,Nat.sub_add_cancel da]
  rw [den]
  field_simp

/- Reinsert the exact fixed prime rows of one source. For an unknown prime,
the only usable fixed children are in O, since all the others already divide
some restored row. Any admissible mass-window certificate can then be used. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
theorem exclude {P F O : Finset ℕ} {T i k u v b : ℕ} {g : ℚ}
    (cert : ∀{Y : Finset ℕ}, Model Y (g*((2:ℚ)^64/(2^64+1))) g →
      Known Y F O → (∀p∈Y\F,608≤p) → False)
    (pr : ∀p∈P,607≤p ∧ p.Prime ∧ ¬3∣p+1) (off : 607∉P)
    (core : ∀p∈F,p≤607 ∧ p.Prime ∧ p≠2 ∧ p≠257 ∧ (¬3∣p+1 ∨ p=5))
    (used : ∀c∈F,c∈O ∨ ∃q∈F,c∣q+1)
    (shift : (∏p∈F,(p+1))=2^u*b) (bare : (∏p∈F,p)=v*b)
    (large : 2^64≤T) (scale : (↑(2^i*257^k : ℕ):ℚ)/(T:ℚ)=g) (g2 : g≤2)
    (raw : (T+1)*2^u*(∏r∈P,(r+1))=2^i*257^k*v*(∏r∈P,r)) : False := by
  let Y := P ∪ F
  have dis : Disjoint P F := disjoint_left.mpr (by
    intro p px pf
    have same := le_antisymm (core p pf).1 (pr p px).1
    exact off (same ▸ px))
  have eqn : (T+1)*(∏p∈Y,(p+1))=2^i*257^k*(∏p∈Y,p) := by
    dsimp only [Y]
    rw [prod_union dis,prod_union dis,shift,bare]
    calc _ = ((T+1)*2^u*(∏r∈P,(r+1)))*b := by ring
         _ = _ := (congrArg (fun n : ℕ => n*b) raw).trans (by ring)
  have allp (p : ℕ) (hp : p∈Y) : p.Prime ∧ p≠2 ∧ p≠257 ∧ (¬3∣p+1 ∨ p=5) := by
    rcases mem_union.mp hp with old|f
    · obtain ⟨n,prime,three⟩ := pr p old
      exact ⟨prime,by omega,by omega,Or.inl three⟩
    · exact (core p f).2
  have model : Model Y (g*((2:ℚ)^64/(2^64+1))) g :=
    window64 (fun p hp => (allp p hp).1) (fun p hp => (allp p hp).2.1)
      (fun h => (allp 257 h).2.2.1 rfl) (fun p hp => (allp p hp).2.2.2)
      large eqn scale g2
  have sub : F⊆Y := fun _ h => mem_union_right _ h
  apply cert model
  · refine ⟨sub,?_⟩
    intro p c hp hc dv
    rcases used c hc with done | ⟨q,hq,edge⟩
    · exact done
    · have cdata := (core c hc).2
      have same := model.rules.same (mem_sdiff.mp hp).1 (sub hq) cdata.1 cdata.2.1 cdata.2.2.1 dv edge
      exact ((mem_sdiff.mp hp).2 (same ▸ hq)).elim
  · intro p hp
    obtain ⟨py,pf⟩ := mem_sdiff.mp hp
    have pp : p∈P := (mem_union.mp py).resolve_right pf
    have n := (pr p pp).1
    have ne : p≠607 := fun same => off (same ▸ pp)
    omega

end OMA.Weight257FiniteSource

/- The Y source at index 1075 has no support in its allowed mass interval.
The 13 states below use the public Weight257Window certificate checker. -/
namespace OMA.Weight257Check1075
open Finset Weight257Window

def target : ℚ := (2:ℚ)^((257^1075:ℕ).log2+1)/257^1075
def need : ℚ := target*((2:ℚ)^64/(2^64+1))
private def floorMass : ℚ := 1936712246444413621507739/1000000000000000000000000
private def ceilMass : ℚ := 193671224644441362161273/100000000000000000000000




private def total : Tree := (Tree.step 23186 440540 2 [7,3,0,3,3,11,3,0,7,3,17,3,5,3,3,7,3,5,3,11,3,11] [(131071,(Tree.step 131072 591553 2 [3,0,3,0,3,7,3,0,3,13,7,3,3,11,3,11,3,11,3] [(263167,(Tree.step 263168 725552 2 [0,3,3,0,13,3,11,3,3,5,11,3,3,107] [(524287,(Tree.step 524288 839131 2 [3,0,3,5,3,107] [(528391,(Tree.step 528392 967734 2 [3,5,3,5,3] []))])),(528391,(Tree.step 528392 838714 2 [3,5,3] []))])),(524287,(Tree.step 524288 684677 2 [3,0,3,5,3] [(528391,(Tree.step 528392 788643 2 [3,5,3] []))])),(528391,(Tree.step 528392 684375 2 [3,5,3] []))])),(263167,(Tree.step 263168 533954 2 [0,3,3,0,13,3,11,3,11,107] [(524287,(Tree.step 524288 614612 2 [3,0,3,107] [(528391,(Tree.step 528392 703640 2 [3,5,3] []))])),(528391,(Tree.step 528392 614369 2 [3] []))]))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem validated :
    validate floorMass ceilMass 6 [607,223,19,7,5,3] [607,223] 608 total = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
theorem reject {Y : Finset ℕ} (model : Model Y need target)
    (state : Known Y {607,223,19,7,5,3} {607,223}) (after : ∀p∈Y\{607,223,19,7,5,3},608≤p) : False := by
  have lb : floorMass≤need := by decide +kernel
  have ub : target≤ceilMass := by decide +kernel
  have outer : Model Y floorMass ceilMass :=
    ⟨model.rules,model.odd,lb.trans model.low,fun S hs => (model.high S hs).trans_le ub⟩
  apply sound outer 6 [607,223,19,7,5,3] [607,223] 608 total _ _ validated
  · simpa using state
  · simpa using after

end OMA.Weight257Check1075

/- The Y source at index 1201 has no support in its allowed mass interval.
The 368 states below use the public Weight257Window certificate checker. -/
namespace OMA.Weight257Check1201
open Finset Weight257Window

def target : ℚ := (2:ℚ)^((257^1201:ℕ).log2+1)/257^1201
def need : ℚ := target*((2:ℚ)^64/(2^64+1))
private def floorMass : ℚ := 592512057573572215058447/500000000000000000000000
private def ceilMass : ℚ := 237004823029428886036227/200000000000000000000000


set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem step_result {lo hi : ℚ} {f m h l n : ℕ} {S O ws : List ℕ} {kids : List (ℕ×Tree)}
    (numeric : decide (Bounds lo hi S O f m h l) = true)
    (catalogue : (decide (h ≤ m) || rows (kids.map Prod.fst) (catalog O m h) ws) = true)
    (next : kids.all (fun z => validate lo hi n (z.1::S) (z.1::O.filter (fun q => ¬q∣z.1+1))
      (z.1+1) z.2) = true) : validate lo hi (n+1) S O f (.step m h l ws kids) = true := by
  simp only [validate,Bool.and_eq_true]
  exact ⟨⟨numeric,catalogue⟩,next⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem all_step {α : Type} {f : α→Bool} {p : α} {l : List α}
    (hp : f p = true) (hl : l.all f = true) : (p::l).all f = true := by
  simp [hp,hl]


private def node367 : Tree := (Tree.step 2113568 2536162 2 [] [])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked367 : validate floorMass ceilMass 14 [2113567,223,31,7] [2113567,223,31] 2113568 node367 = true := by decide +kernel

private def node365 : Tree := (Tree.step 528392 3060853 2 [3,7,29,3,3,0,13,3,3,37,3,5,5,3,7,3,11,3] [(2113567,(Tree.step 2113568 3600669 2 [5,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked365 : validate floorMass ceilMass 14 [528391,223,31,7] [528391,223,31] 528392 node365 = true := by decide +kernel

private def node352 : Tree := (Tree.step 524288 3067477 2 [3,7,3,29,3,0,3,0,13,3,3,37,3,5,5,3,7,3,0,3] [(528391,(Tree.step 528392 4643192 2 [3,7,3,29,3,13,3,0,3,13,3,1567,3,37,3,0,3,5,3,5,3,17,7,3,5,3,0,3,5,11,3,29] [(1048573,(Tree.step 1048574 5750267 2 [3,7,3,29,3,13,3,0,3,3,1567,37,3,0,5,3,3,17,3,5,3,11,3,29,5,3] [(2113567,(Tree.step 2113568 7088816 2 [3,13,3,1567,3,0,3,17,5,3,3,29,3,47] [(4095037,(Tree.step 4095038 7616183 2 [3,13,3,17,3,29,3,47] []))])),(4095037,(Tree.step 4095038 6124161 2 [3,13,3,29,3] []))])),(2113567,(Tree.step 2113568 5579913 2 [3,13,3,1567,3,0,3,17,5,3,5,29,47] [(4095037,(Tree.step 4095038 5901572 2 [3,13,3,5,29,47] []))])),(4095037,(Tree.step 4095038 4883962 2 [3,13,3,5,29] []))])),(1048573,(Tree.step 1048574 3563946 2 [3,7,29,3,3,0,3,37,5,3,3,5,3,5] [(2113567,(Tree.step 2113568 4244158 2 [3,13,3,1567,3,0,3,17,5,3,3,47] [(4095037,(Tree.step 4095038 4444431 2 [3,13,3,3,47] []))]))])),(2113567,(Tree.step 2113568 3609039 2 [5,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked352 : validate floorMass ceilMass 14 [524287,223,31,7] [524287,223,31] 524288 node352 = true := by decide +kernel

private def node351 : Tree := (Tree.step 4095038 4459247 2 [3,13,3,3] [])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked351 : validate floorMass ceilMass 13 [4095037,263167,223,31,7] [4095037,263167,223] 4095038 node351 = true := by decide +kernel

private def node349 : Tree := (Tree.step 2113568 5133491 2 [3,13,3,1567,3,0,3,17,5,3,3,47] [(4095037,(Tree.step 4095038 5429415 2 [3,13,3,3,47] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked349 : validate floorMass ceilMass 13 [2113567,263167,223,31,7] [2113567,263167,223,31] 2113568 node349 = true := by decide +kernel

private def node345 : Tree := (Tree.step 528392 7513930 2 [3,7,3,29,3,13,3,0,3,13,3,1567,3,37,3,0,3,5,3,17,5,3,17,3,7,3,5,3,3,23,3,5,3,11,3,29] [(2113567,(Tree.step 2113568 9660534 2 [3,47,13,3,3,7,1567,3,3,1777,0,3,3,17,17,3,5,3,3,23,3,7,29,3,47,3] [(4095037,(Tree.step 4095038 10667118 2 [3,47,13,3,3,7,17,3,3,7,29,3,47,3,17] []))])),(4095037,(Tree.step 4095038 8165341 2 [3,13,3,17,3,3,29] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked345 : validate floorMass ceilMass 13 [528391,263167,223,31,7] [528391,263167,223,31] 528392 node345 = true := by decide +kernel

private def node344 : Tree := (Tree.step 4095038 8208512 2 [3,13,3,17,3,3,5,17] [])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked344 : validate floorMass ceilMass 12 [4095037,524287,263167,223,31,7] [4095037,524287,263167,223] 4095038 node344 = true := by decide +kernel

private def node342 : Tree := (Tree.step 2113568 9716155 2 [3,47,13,3,3,7,1567,3,3,1777,0,3,3,17,17,3,5,3,3,23,3,7,5,3,47,3] [(4095037,(Tree.step 4095038 10734974 2 [3,47,13,3,3,7,17,3,3,7,5,3,47,3,17] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked342 : validate floorMass ceilMass 12 [2113567,524287,263167,223,31,7] [2113567,524287,263167,223,31] 2113568 node342 = true := by decide +kernel

private def node336 : Tree := (Tree.step 1048574 10991680 2 [3,7,3,47,29,3,13,3,3,0,3,7,3,1567,3,37,3,1777,0,3,5,3,17,3,17,3,3,5,3,3,23,3,5,3,7,5,3,7] [(2113567,(Tree.step 2113568 15438211 2 [3,47,13,3,3,7,1567,3,3,1777,0,3,3,17,3,17,3,5,5,3,0,3,23,3,3,7,3,7,47,3] [(4095037,(Tree.step 4095038 21088445 3 [3,47,3,13,3,0,3,7,3,17,3,3,5,3,7,3,3,7,3,47,3,5,17,3] [(16842751,(Tree.step 16842752 23560026 3 [3,5] []))])),(14157823,(Tree.step 14157824 14850914 2 [] []))])),(4095037,(Tree.step 4095038 12443908 2 [3,47,13,3,3,7,17,3,3,7,3,7,17] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked336 : validate floorMass ceilMass 12 [1048573,524287,263167,223,31,7] [1048573,263167,223,31] 1048574 node336 = true := by decide +kernel

private def node335 : Tree := (Tree.step 16842752 28329640 3 [3,3,83] [])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked335 : validate floorMass ceilMass 11 [16842751,528391,524287,263167,223,31,7] [16842751,528391,524287,263167,223,31] 16842752 node335 = true := by decide +kernel

private def node333 : Tree := (Tree.step 16777184 26507543 3 [3,0,3,3,83] [(16842751,(Tree.step 16842752 29961662 3 [3,5,3,139,3,5,83] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked333 : validate floorMass ceilMass 11 [16777183,528391,524287,263167,223,31,7] [16777183,528391,263167,223,31] 16777184 node333 = true := by decide +kernel

private def node329 : Tree := (Tree.step 16316354 24717471 3 [3,0,3,0,83] [(16777183,(Tree.step 16777184 26144043 3 [3,0,3,83] [(16842751,(Tree.step 16842752 29793479 3 [3,5,3,139,83] []))])),(16842751,(Tree.step 16842752 28074330 3 [3,83] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked329 : validate floorMass ceilMass 11 [16316353,528391,524287,263167,223,31,7] [16316353,528391,524287,223] 16316354 node329 = true := by decide +kernel

private def node325 : Tree := (Tree.step 14157824 24930733 3 [3,0,3,3,0,83] [(16777183,(Tree.step 16777184 26382752 3 [3,0,3,3,83] [(16842751,(Tree.step 16842752 30082262 3 [3,83,5] []))])),(16842751,(Tree.step 16842752 28330605 3 [3,83,5] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked325 : validate floorMass ceilMass 11 [14157823,528391,524287,263167,223,31,7] [14157823,528391,524287,263167] 14157824 node325 = true := by decide +kernel

private def node321 : Tree := (Tree.step 4095038 31887928 3 [3,47,3,13,3,0,3,7,3,17,3,5,3,5,3,139,3,7,3,5,3,0,29,3,83,17,3] [(16777183,(Tree.step 16777184 34124459 3 [3,31,0,3,3,41,3,5,3,139,3,5,83,3,5,5] [(16842751,(Tree.step 16842752 39217787 3 [31,3,3,41,3,5,3,139,5,83,3,5,5,23] []))])),(16842751,(Tree.step 16842752 36467911 3 [31,3,3,41,3,5,3,139,5,3,83,3,5,23] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked321 : validate floorMass ceilMass 11 [4095037,528391,524287,263167,223,31,7] [4095037,528391,524287,263167,223] 4095038 node321 = true := by decide +kernel

private def node303 : Tree := (Tree.step 2113568 45554774 3 [3,47,3,31,13,3,0,3,3,7,3,41,3,1567,3,23,3,3,1777,3,7,0,3,1607,3,3,17,3,5,17,3,5,3,139,5,3,0,3,3,23,3,5,3,7,3,5,0,3,5,3,0,3,0,29,3,83,3,17,47,3,5,3] [(4095037,(Tree.step 4095038 71051779 3 [3,47,3,31,3,13,3,0,3,11,3,7,3,41,3,3,223,17,3,5,3,3,5,3,11,139,3,3,7,3,5,3,5,3,0,3,5,29,3,83,3,13,47,3,5,3,17,17,3,5,3] [(16777183,(Tree.step 16777184 82294306 3 [3,31,3,0,3,11,3,41,3,3,223,5,3,3,11,139,3,3,5,3,83,3,13,5,3,17,5,3,5,3] [(16842751,(Tree.step 16842752 103994633 3 [31,3,3,11,3,41,3,3,223,5,3,3,11,139,3,5,3,83,3,13,5,3,17,5,3,5,3,23,3] []))])),(16842751,(Tree.step 16842752 87549686 3 [31,3,3,11,3,41,3,3,223,5,3,3,11,139,3,5,3,3,5,83,3,13,5,3,17,5,3,23,3] []))])),(14157823,(Tree.step 14157824 47551339 3 [3,31,0,3,3,41,3,3,5,0,3,83,3,5,3,5] [(16777183,(Tree.step 16777184 52702127 3 [3,31,0,3,3,41,3,3,5,83,3,5,3,5,5] [(16842751,(Tree.step 16842752 63150640 3 [31,3,3,41,3,5,83,3,5,3,5,3,5,23] []))])),(16842751,(Tree.step 16842752 56313009 3 [31,3,3,41,3,5,3,83,3,5,3,5,23] []))])),(16316353,(Tree.step 16316354 46833772 3 [3,31,0,3,3,41,3,5,3,139,0,3,83,3,5,3,5] [(16777183,(Tree.step 16777184 51822125 3 [3,31,0,3,3,41,3,5,3,139,83,3,5,3,5,5] [(16842751,(Tree.step 16842752 61971018 3 [31,3,3,41,3,5,3,3,11,139,3,83,3,5,3,5,5,23] []))])),(16842751,(Tree.step 16842752 55373104 3 [31,3,3,41,3,5,3,139,3,83,3,5,3,5,23] []))])),(16777183,(Tree.step 16777184 49927948 3 [3,31,0,3,3,41,3,3,7,3,5,3,139,3,5,3,5,3,83,3,17,5,3,5] [(16842751,(Tree.step 16842752 58768842 3 [31,3,3,41,3,3,7,3,5,3,3,11,139,3,5,5,3,5,3,83,3,17,5,3,5,23] []))])),(16842751,(Tree.step 16842752 53129250 3 [31,3,3,41,3,3,7,3,5,3,139,3,5,5,3,3,0,83,3,17,5,3,23] [(32505793,(Tree.step 32505794 52510063 3 [31,3,41,3,5,3,3,23] []))])),(32505793,(Tree.step 32505794 44633531 3 [31,3,41,3,5,3,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked303 : validate floorMass ceilMass 11 [2113567,528391,524287,263167,223,31,7] [2113567,528391,524287,263167,223,31] 2113568 node303 = true := by decide +kernel

private def node302 : Tree := (Tree.step 116916224 151512351 3 [7,3,743,3,3,8837,3,13,3,3,3,19,13,3] [])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked302 : validate floorMass ceilMass 10 [116916223,1048573,528391,524287,263167,223,31,7] [116916223,1048573,528391,263167,31] 116916224 node302 = true := by decide +kernel

private def node298 : Tree := (Tree.step 16842752 220508807 3 [31,3,7,3,11,3,3,41,3,743,3,223,3,3,19,3,7,3,8837,3,19,3,5,3,0,3,11,3,139,3,5,3,5,3,5,3,1787,5,3,13,3,3,5,3,19,83,3,13,3,17,3,19,5,3,13,5,3,23,3,0] [(116916223,(Tree.step 116916224 234793662 3 [7,3,743,3,3,8837,3,13,3,3,3,19,13,3,0,5] [(134742007,(Tree.step 134742008 248777716 3 [3,743,3,3,3,5] []))])),(134742007,(Tree.step 134742008 232798511 3 [3,743,3,23,3,3,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked298 : validate floorMass ceilMass 10 [16842751,1048573,528391,524287,263167,223,31,7] [16842751,1048573,528391,263167,223,31] 16842752 node298 = true := by decide +kernel

private def node282 : Tree := (Tree.step 16316354 194709005 3 [3,31,3,7,0,3,11,3,3,41,3,743,3,223,3,5,3,0,3,11,3,139,3,5,83,3,13,3,3,5,3,13,5,3,0] [(16842751,(Tree.step 16842752 365719462 3 [31,3,7,3,3,11,3,23,3,41,3,743,3,3,223,3,11,5,3,0,3,3,11,3,5,139,3,5,3,83,3,13,3,3257,3,5,5,3,13,3,5,3,0,3,23,3,0,3] [(116916223,(Tree.step 116916224 409936754 3 [7,3,3,23,743,3,3,11,3,3257,3,13,3,0,3,0,3,5] [(130530823,(Tree.step 130530824 459722051 3 [7,3,3,23,743,3,3,11,3,3257,3,13,3,0,3,5,5] [(134742007,(Tree.step 134742008 521020442 3 [3,3,23,743,3,3,11,3,3257,3,3,5,3,5,0] [(269484013,(Tree.step 269484014 558237566 3 [233,23,3,3,7,11,3,3257,3,3,83,5,3,3,3,5] []))]))])),(134742007,(Tree.step 134742008 457983708 3 [3,3,23,743,3,3,11,3,3257,3,3,3,5,0] [(269484013,(Tree.step 269484014 486493640 3 [23,3,11,3257,3,3] []))]))])),(130530823,(Tree.step 130530824 404831583 3 [7,3,3,23,743,3,3,11,3,5,3,3,3257,3,5,13,3,0,3,5] [(134742007,(Tree.step 134742008 451620983 3 [3,3,23,743,3,3,11,3,5,3,3,3257,3,5,3,5,0] [(269484013,(Tree.step 269484014 479320291 3 [23,3,11,5,3,17,3257,3,3,17] []))]))])),(134742007,(Tree.step 134742008 403482963 3 [3,3,23,743,3,3,11,3,5,3,3,3257,3,5,3,3,0] [(269484013,(Tree.step 269484014 425448466 3 [23,3,11,3257,3] []))]))])),(116916223,(Tree.step 116916224 207508202 3 [7,3,743,3,3,13,0] [(130530823,(Tree.step 130530824 220490396 3 [7,3,743,3,3,13] []))])),(130530823,(Tree.step 130530824 206095157 3 [7,3,743,3,3,13] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked282 : validate floorMass ceilMass 10 [16316353,1048573,528391,524287,263167,223,31,7] [16316353,1048573,528391,223] 16316354 node282 = true := by decide +kernel

private def node278 : Tree := (Tree.step 14157824 208777389 3 [3,31,3,7,0,3,11,3,3,41,3,743,3,223,3,3,5,3,13,3,83,3,13,3,3,5,3,13,5,3,7] [(16842751,(Tree.step 16842752 414572177 3 [31,3,7,3,3,11,3,23,3,41,3,743,3,3,223,3,11,5,3,13,3,3,5,83,3,13,3,3257,3,5,3,13,3,5,3,7,3,23,3,0,3] [(134742007,(Tree.step 134742008 463777084 3 [3,3,23,743,3,3,11,3,3,5,3,3257,3,3,3,5,0] [(269484013,(Tree.step 269484014 493035904 3 [23,3,11,5,3257,3,5] []))]))]))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked278 : validate floorMass ceilMass 10 [14157823,1048573,528391,524287,263167,223,31,7] [14157823,1048573,528391,263167] 14157824 node278 = true := by decide +kernel

private def node277 : Tree := (Tree.step 5001083 145031421 3 [47,3,31,3,7,3,0,3,11,3,7,3,41,3,743,3,223,3,3,23,3,19,3,1777,3,7,3,8837,3,1607,3,19,3,17,3,5,3,0,3,5,3,11,3,139,3,5,3,0,3,5,3,23,3,5,3,1787,7,3,5,3,13,3,0,3,5,3,19,3,83,3,13,3,17,3,19,7,3,5,3,13,5,3] [(14157823,node278),(16316353,node282),(16842751,node298),(116916223,node302)])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked277 : validate floorMass ceilMass 11 [1048573,528391,524287,263167,223,31,7] [1048573,528391,263167,223,31] 1048574 node277 = true := 
  step_result (lo:=floorMass) (hi:=ceilMass) (S:=[1048573,528391,524287,263167,223,31,7]) (O:=[1048573,528391,263167,223,31]) (f:=1048574) (n:=10) (m:=5001083) (h:=145031421) (l:=3) (by decide +kernel) (by decide +kernel) (all_step checked278 (all_step checked282 (all_step checked298 (all_step checked302 rfl))))

private def node276 : Tree := (Tree.step 866827 25137978 3 [3,7,3,47,3,29,3,13,3,0,3,0,3,7,3,13,3,1567,3,23,3,37,3,1777,3,0,3,1607,3,5,3,17,3,5,3,17,3,5,7,3,5,3,0,3,23,3,3,5,3,7,3,0,0,3,5,3,0,11,3,29,3,83] [(1048573,node277),(2113567,node303),(4095037,node321),(14157823,node325),(16316353,node329),(16777183,node333),(16842751,node335)])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked276 : validate floorMass ceilMass 12 [528391,524287,263167,223,31,7] [528391,524287,263167,223,31] 528392 node276 = true := 
  step_result (lo:=floorMass) (hi:=ceilMass) (S:=[528391,524287,263167,223,31,7]) (O:=[528391,524287,263167,223,31]) (f:=528392) (n:=11) (m:=866827) (h:=25137978) (l:=3) (by decide +kernel) (by decide +kernel) (all_step checked277 (all_step checked303 (all_step checked321 (all_step checked325 (all_step checked329 (all_step checked333 (all_step checked335 rfl)))))))

private def node275 : Tree := (Tree.step 524288 7550472 2 [3,7,3,3,29,3,13,0,3,0,3,13,3,1567,3,37,3,0,3,5,3,17,5,3,17,3,7,3,5,3,3,23,107,3,5,3,0,3,5] [(528391,node276),(1048573,node336),(2113567,node342),(4095037,node344)])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked275 : validate floorMass ceilMass 13 [524287,263167,223,31,7] [524287,263167,223,31] 524288 node275 = true := 
  step_result (lo:=floorMass) (hi:=ceilMass) (S:=[524287,263167,223,31,7]) (O:=[524287,263167,223,31]) (f:=524288) (n:=12) (m:=524288) (h:=7550472) (l:=2) (by decide +kernel) (by decide +kernel) (all_step checked276 (all_step checked336 (all_step checked342 (all_step checked344 rfl))))

private def node274 : Tree := (Tree.step 263168 4239416 2 [0,3,7,3,3,29,3,13,3,0,3,0,3,3,13,3,1567,7,3,37,3,0,13,3,5,3,3,5,3,17,3,7,3,5,3,107,3,5,3] [(524287,node275),(528391,node345),(2113567,node349),(4095037,node351)])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked274 : validate floorMass ceilMass 14 [263167,223,31,7] [263167,223,31] 263168 node274 = true := 
  step_result (lo:=floorMass) (hi:=ceilMass) (S:=[263167,223,31,7]) (O:=[263167,223,31]) (f:=263168) (n:=13) (m:=263168) (h:=4239416) (l:=2) (by decide +kernel) (by decide +kernel) (all_step checked275 (all_step checked345 (all_step checked349 (all_step checked351 rfl))))

private def node273 : Tree := (Tree.step 2113568 4835944 2 [3,13,3,3,17,3,47] [])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked273 : validate floorMass ceilMass 13 [2113567,253951,223,31,7] [2113567,253951,223] 2113568 node273 = true := by decide +kernel

private def node270 : Tree := (Tree.step 528392 7184196 2 [3,7,3,29,3,13,3,0,3,3,5,3,5,3,17,3,587,3,11,3,29] [(2113567,(Tree.step 2113568 9387946 2 [3,47,13,3,3,7,3,17,17,3,3,0,29,3,47,3] [(8126431,(Tree.step 8126432 9884417 2 [47,3,7,3,3] []))]))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked270 : validate floorMass ceilMass 13 [528391,253951,223,31,7] [528391,253951,223] 528392 node270 = true := by decide +kernel

private def node268 : Tree := (Tree.step 2113568 9445058 2 [3,47,13,3,3,7,3,17,17,3,3,0,5,3,47,3] [(8126431,(Tree.step 8126432 9947750 2 [47,3,7,3,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked268 : validate floorMass ceilMass 12 [2113567,524287,253951,223,31,7] [2113567,524287,253951,223] 2113568 node268 = true := by decide +kernel

private def node261 : Tree := (Tree.step 1048574 10743923 2 [3,7,3,47,29,3,13,3,3,0,3,7,5,3,17,3,17,3,587,3,0,5,3,7] [(2113567,(Tree.step 2113568 15525224 2 [3,47,13,3,3,7,3,17,3,17,3,5,3,0,3,7,47,3] [(8126431,(Tree.step 8126432 19876253 3 [47,3,3,0,7,3,3,5,7,3,3,5,0] [(16252861,(Tree.step 16252862 20819240 3 [3,0,3,3,5] [(16842751,(Tree.step 16842752 23434255 3 [3,5] []))])),(16842751,(Tree.step 16842752 22324310 3 [3,5] []))]))])),(8126431,(Tree.step 8126432 11465773 2 [47,3,7,7] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked261 : validate floorMass ceilMass 12 [1048573,524287,253951,223,31,7] [1048573,253951,223] 1048574 node261 = true := by decide +kernel

private def node260 : Tree := (Tree.step 16842752 30323250 3 [3,5,3,139,83] [])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked260 : validate floorMass ceilMass 11 [16842751,528391,524287,253951,223,31,7] [16842751,528391,524287,253951,223] 16842752 node260 = true := by decide +kernel

private def node258 : Tree := (Tree.step 16777184 28238844 3 [3,0,3,83] [(16842751,(Tree.step 16842752 32338745 3 [3,5,3,139,83] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked258 : validate floorMass ceilMass 11 [16777183,528391,524287,253951,223,31,7] [16777183,528391,253951,223] 16777184 node258 = true := by decide +kernel

private def node250 : Tree := (Tree.step 8126432 30246023 3 [47,3,3,0,7,3,3,5,5,3,139,3,0,3,83,0] [(16252861,(Tree.step 16252862 32485042 3 [3,0,3,5,3,139,0,83] [(16777183,(Tree.step 16777184 34994627 3 [3,31,0,3,3,41,3,5,3,139,83,3,37,5] [(16842751,(Tree.step 16842752 40720367 3 [31,3,3,41,3,5,3,139,83,3,37,5,23] []))])),(16842751,(Tree.step 16842752 37575520 3 [31,3,3,41,3,5,3,139,3,83,3,37,23] []))])),(16777183,(Tree.step 16777184 32410062 3 [3,0,3,5,3,139,83] [(16842751,(Tree.step 16842752 37482134 3 [31,3,3,41,3,5,3,139,83,3,3,5,23] []))])),(16842751,(Tree.step 16842752 34801113 3 [31,3,3,41,3,5,3,139,3,83,3,3,23] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked250 : validate floorMass ceilMass 11 [8126431,528391,524287,253951,223,31,7] [8126431,528391,524287,223] 8126432 node250 = true := by decide +kernel

private def node229 : Tree := (Tree.step 2113568 53446267 3 [3,47,3,31,13,3,0,3,3,7,3,41,3,3,17,3,5,17,3,5,3,139,3,0,3,0,5,3,0,3,29,3,83,3,47,3,5,3] [(8126431,(Tree.step 8126432 69122365 3 [47,3,31,3,3,0,3,11,7,3,41,3,3,223,3,5,3,5,3,11,139,3,3,0,3,5,3,83,3,13,3,5,3,17,0,3,0] [(16252861,(Tree.step 16252862 81001466 3 [3,31,3,0,3,11,3,41,3,3,223,5,3,3,11,139,3,0,3,5,83,3,13,5,3,17,37,3] [(16777183,(Tree.step 16777184 97180603 3 [3,31,3,0,3,11,3,41,3,3,223,5,3,3,11,139,3,83,3,13,5,3,17,37,3,5,3] [(16842751,(Tree.step 16842752 129685003 3 [31,3,3,11,3,41,3,3,223,5,3,0,3,11,3,139,3,5,83,3,13,5,3,17,37,3,5,3,23,3] [(116916223,(Tree.step 116916224 134497465 3 [7,23,19] []))]))])),(16842751,(Tree.step 16842752 103801999 3 [31,3,3,11,3,41,3,3,223,5,3,3,11,139,3,3,5,83,3,13,5,3,17,37,3,23,3] []))])),(16777183,(Tree.step 16777184 80568742 3 [3,31,3,0,3,11,3,41,3,3,223,5,3,3,11,139,3,83,3,13,5,3,17,3,0,5,3] [(16842751,(Tree.step 16842752 103137932 3 [31,3,3,11,3,41,3,3,223,5,3,3,11,139,3,83,3,13,5,3,17,3,0,5,3,23,3] [(65011447,(Tree.step 65011448 108700811 3 [3,11,3,223,13,17,3,3] []))])),(65011447,(Tree.step 65011448 84165514 3 [3,11,3,223,13,17,3] []))])),(16842751,(Tree.step 16842752 86069721 3 [31,3,3,11,3,41,3,3,223,5,3,3,11,139,3,3,5,83,3,13,5,3,17,3,0,23,3] [(65011447,(Tree.step 65011448 89909483 3 [3,11,3,223,5,13,17,3] []))])),(65011447,(Tree.step 65011448 71753064 3 [3,11,3,223,5,13,17] []))])),(16777183,(Tree.step 16777184 60041868 3 [3,31,0,3,3,41,3,5,3,3,11,139,3,0,83,3,5,3,5] [(16842751,(Tree.step 16842752 73178172 3 [31,3,3,11,3,41,3,3,223,5,3,3,11,139,3,0,3,83,3,13,5,3,17,5,3,23,3] [(32505727,(Tree.step 32505728 78908560 3 [31,3,3,11,41,3,3,223,3,11,3,3,13,3,17,5,3,23,3,13] []))])),(32505727,(Tree.step 32505728 64126308 3 [31,3,41,3,3,11,3,3,3,5] []))])),(16842751,(Tree.step 16842752 64151866 3 [31,3,3,41,3,5,3,3,11,139,3,0,3,83,3,5,3,23] [(32505727,(Tree.step 32505728 68513657 3 [31,3,3,11,41,3,3,223,3,11,3,3,5,3,13,3,17,23,3,13] []))])),(32505727,(Tree.step 32505728 56658636 3 [31,3,41,3,3,3,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked229 : validate floorMass ceilMass 11 [2113567,528391,524287,253951,223,31,7] [2113567,528391,524287,253951,223] 2113568 node229 = true := by decide +kernel

private def node228 : Tree := (Tree.step 261061628 463696818 3 [3,23,3,11,3257,3,3] [])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked228 : validate floorMass ceilMass 10 [261061627,1048573,528391,524287,253951,223,31,7] [261061627,1048573,528391,223] 261061628 node228 = true := by decide +kernel

private def node226 : Tree := (Tree.step 116916224 504624962 3 [7,3,3,23,743,3,3,11,577,3,3,0,3,3257,3,13,3,5,3] [(261061627,(Tree.step 261061628 543537680 3 [3,233,23,3,3,7,11,3,3257,3,3,83,3,5,3,3,23] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked226 : validate floorMass ceilMass 10 [116916223,1048573,528391,524287,253951,223,31,7] [116916223,1048573,528391,253951] 116916224 node226 = true := by decide +kernel

private def node224 : Tree := (Tree.step 32505728 862773998 3 [31,3,7,3,233,3,11,3,23,3,41,3,743,3,7,3,223,3,11,3,3,0,3,5,11,3,5,3,3,5,3,17,3,13,3,3257,3,3,83,5,3,5,3,13,3,5,3,17,13,3,5,3] [(116916223,(Tree.step 116916224 1187268605 3 [7,3,233,3,3,23,3,239,743,3,7,3,3,11,3,13,3,3257,3,11,3,83,3,13,3,5,3,3,11,3,5,3,7,5,3,17] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked224 : validate floorMass ceilMass 10 [32505727,1048573,528391,524287,253951,223,31,7] [32505727,1048573,528391,223] 32505728 node224 = true := by decide +kernel

private def node223 : Tree := (Tree.step 7541210624 12926530523 4 [7,3,102679,3,73,3089,3,3,7,5,3,11,3] [])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked223 : validate floorMass ceilMass 9 [7541210623,16842751,1048573,528391,524287,253951,223,31,7] [7541210623,16842751,1048573,528391,253951] 7541210624 node223 = true := by decide +kernel

private def node222 : Tree := (Tree.step 7482616928 12148045613 4 [7,3,102679,3,73,3089,3,3,7,11,3] [])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked222 : validate floorMass ceilMass 9 [7482616927,16842751,1048573,528391,524287,253951,223,31,7] [7482616927,16842751,528391,253951] 7482616928 node222 = true := by decide +kernel

private def node219 : Tree := (Tree.step 4311744512 14264932880 4 [7,3,3,102679,29,3,73,5,3,0,3,3089,3,19,439,3,3,7,3,5,3,0,11,3,5,7] [(7482616927,(Tree.step 7482616928 14224590913 4 [7,3,102679,3,73,3089,3,3,7,11,3,7] [])),(7541210623,(Tree.step 7541210624 15079937674 4 [7,3,102679,3,73,3089,3,3,7,5,3,11,3,7] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked219 : validate floorMass ceilMass 9 [4311744511,16842751,1048573,528391,524287,253951,223,31,7] [4311744511,16842751,1048573,528391,253951,223] 4311744512 node219 = true := by decide +kernel

private def node198 : Tree := (Tree.step 2164293632 15741307341 4 [3,7,0,3,3,102679,3,29,3,73,3,5,3,5,3,43,3,0,3,3,5,3,3089,13,3,3,19,3,439,3,41,3,7,5,3,7,3,5,5,3,3,0,3,3,11,3,5,3,0,3] [(4311744511,(Tree.step 4311744512 18578730255 4 [7,3,3,13,3,102679,3,29,3,8353,73,3,5,3,3,43,0,3,3,5,3089,3,3,2213,19,3,439,3,0,3,7,3,3,7,5,3,3,179,0,3,11,3,3,105337,5,3,0,3,181,7,3] [(4328587261,(Tree.step 4328587262 21016727567 4 [7,3,3,13,3,102679,3,29,3,8353,73,3,5,3,3,43,0,3,3,5,3089,3,3,2213,19,3,3,0,3,7,3,3,7,5,3,3,179,0,3,11,3,3,105337,5,3,7,3,54151,3] [(7482616927,(Tree.step 7482616928 21513845084 4 [7,3,3,13,102679,3,3,8353,73,3,3089,3,3,2213,3,0,7,3,11,3,3,105337,7,3,54151,3,19] [(17314316287,(Tree.step 17314316288 22305728140 4 [3,8353,3,105337,3] []))])),(7541210623,(Tree.step 7541210624 22728700549 4 [7,3,3,13,102679,3,3,8353,73,3,3089,3,3,2213,3,0,7,3,5,3,3,179,11,3,3,105337,7,3,54151,3,5] [(17314316287,(Tree.step 17314316288 23564746819 4 [3,8353,3,105337,3] []))])),(17314316287,(Tree.step 17314316288 21729596495 4 [3,8353,3,105337,3] []))])),(7482616927,(Tree.step 7482616928 18838660059 4 [7,3,3,13,102679,3,3,8353,73,3,3089,3,3,2213,3,0,7,3,11,3,3,105337,3,181,7,3,19] [(17314316287,(Tree.step 17314316288 19443084161 4 [3,8353,3,105337,181] []))])),(7541210623,(Tree.step 7541210624 19904030449 4 [7,3,3,13,102679,3,3,8353,73,3,3089,3,3,2213,3,0,7,3,5,3,3,179,11,3,3,105337,3,181,7,3,5] [(17314316287,(Tree.step 17314316288 20542267992 4 [3,8353,3,105337,181] []))])),(17314316287,(Tree.step 17314316288 19133619216 4 [3,8353,3,105337,181] []))])),(4328587261,(Tree.step 4328587262 17566514554 4 [7,3,3,13,3,102679,3,29,3,8353,73,3,5,3,3,43,0,3,3,5,3089,3,3,2213,19,3,3,0,3,7,3,3,7,5,3,3,179,0,3,11,3,3,105337,5,3,54151,3] [(7482616927,(Tree.step 7482616928 17753541754 4 [7,3,3,13,102679,3,3,8353,73,3,3089,3,3,2213,3,0,7,3,11,3,3,105337,54151,3,19] [(17314316287,(Tree.step 17314316288 18322865249 4 [3,8353,3,105337,3] []))])),(7541210623,(Tree.step 7541210624 18819001047 4 [7,3,3,13,102679,3,3,8353,73,3,3089,3,3,2213,3,0,7,3,5,3,3,179,11,3,3,105337,54151,3,5] [(17314316287,(Tree.step 17314316288 19422144124 4 [3,8353,3,105337,3] []))])),(17314316287,(Tree.step 17314316288 18090927049 4 [3,8353,3,105337,3] []))])),(7482616927,(Tree.step 7482616928 15790937230 4 [7,3,102679,3,73,3089,3,3,7,11,3,3,19] [])),(7541210623,(Tree.step 7541210624 16739646156 4 [7,3,102679,3,73,3089,3,3,2213,3,7,5,3,11,3,3,5] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked198 : validate floorMass ceilMass 9 [2164293631,16842751,1048573,528391,524287,253951,223,31,7] [2164293631,16842751,1048573,528391,253951,223] 2164293632 node198 = true := by decide +kernel

private def node197 : Tree := (Tree.step 7541210624 16768652811 4 [7,3,102679,3,73,3089,3,3,2213,3,7,5,3,11,3,3,5] [])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked197 : validate floorMass ceilMass 8 [7541210623,2147483647,16842751,1048573,528391,524287,253951,223,31,7] [7541210623,2147483647,16842751,1048573,528391,253951] 7541210624 node197 = true := by decide +kernel

private def node196 : Tree := (Tree.step 7482616928 15818313571 4 [7,3,102679,3,73,3089,3,3,7,11,3,3,19] [])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked196 : validate floorMass ceilMass 8 [7482616927,2147483647,16842751,1048573,528391,524287,253951,223,31,7] [7482616927,2147483647,16842751,528391,253951] 7482616928 node196 = true := by decide +kernel

private def node190 : Tree := (Tree.step 4311744512 18612532148 4 [7,3,3,13,3,102679,3,29,3,8353,73,3,5,3,3,43,0,3,3,5,3089,3,3,2213,19,3,439,3,0,3,7,3,3,7,5,3,3,179,0,3,11,3,3,105337,5,3,3,5,7,3] [(7482616927,(Tree.step 7482616928 18875405164 4 [7,3,3,13,102679,3,3,8353,73,3,3089,3,3,2213,3,0,7,3,11,3,3,105337,3,5,7,3,19] [(17314316287,(Tree.step 17314316288 19482227419 4 [3,8353,3,105337] []))])),(7541210623,(Tree.step 7541210624 19942831848 4 [7,3,3,13,102679,3,3,8353,73,3,3089,3,3,2213,3,0,7,3,5,3,3,179,11,3,3,105337,3,5,7,3,5] [(17314316287,(Tree.step 17314316288 20583600262 4 [3,8353,3,105337] []))])),(17314316287,(Tree.step 17314316288 19169472324 4 [3,8353,3,105337] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked190 : validate floorMass ceilMass 8 [4311744511,2147483647,16842751,1048573,528391,524287,253951,223,31,7] [4311744511,2147483647,16842751,1048573,528391,253951,223] 4311744512 node190 = true := by decide +kernel

private def node189 : Tree := (Tree.step 17314316288 21764290870 4 [3,8353,3,105337,181] [])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked189 : validate floorMass ceilMass 7 [17314316287,2164293631,2147483647,16842751,1048573,528391,524287,253951,223,31,7] [17314316287,2164293631,2147483647,16842751,1048573,253951,223] 17314316288 node189 = true := by decide +kernel

private def node187 : Tree := (Tree.step 7541210624 22766661479 4 [7,3,3,13,102679,3,3,8353,73,3,3089,3,3,2213,3,0,7,3,5,3,3,179,11,3,3,105337,3,5,3,181,5] [(17314316287,(Tree.step 17314316288 23605554308 4 [3,8353,3,105337,181] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked187 : validate floorMass ceilMass 7 [7541210623,2164293631,2147483647,16842751,1048573,528391,524287,253951,223,31,7] [7541210623,2164293631,2147483647,16842751,1048573,528391,253951] 7541210624 node187 = true := by decide +kernel

private def node185 : Tree := (Tree.step 7482616928 21549799964 4 [7,3,3,13,102679,3,3,8353,73,3,3089,3,3,2213,3,0,7,3,11,3,3,105337,3,5,3,181,19] [(17314316287,(Tree.step 17314316288 22344380970 4 [3,8353,3,105337,181] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked185 : validate floorMass ceilMass 7 [7482616927,2164293631,2147483647,16842751,1048573,528391,524287,253951,223,31,7] [7482616927,2164293631,2147483647,16842751,528391,253951] 7482616928 node185 = true := by decide +kernel

private def node179 : Tree := (Tree.step 4328587262 24234233700 4 [7,3,3,13,3,102679,3,29,3,8353,73,3,5,3,3,43,0,3,3,5,3089,3,3,2213,19,3,3,0,3,7,3,3,7,5,3,3,179,0,3,11,3,3,105337,5,3,3,5,54151,3] [(7482616927,(Tree.step 7482616928 25123414300 4 [7,3,3,13,102679,3,3,8353,73,3,3089,3,3,2213,3,0,7,3,11,3,3,105337,3,5,54151,3,19] [(17314316287,(Tree.step 17314316288 26210021676 4 [3,8353,3,105337,3] []))])),(7541210623,(Tree.step 7541210624 26539256634 4 [7,3,3,13,102679,3,3,8353,73,3,3089,3,3,2213,3,0,7,3,5,3,3,179,11,3,3,105337,3,5,54151,3,5] [(17314316287,(Tree.step 17314316288 27686208434 4 [3,8353,3,105337,3] []))])),(17314316287,(Tree.step 17314316288 25187027990 4 [3,8353,3,105337,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked179 : validate floorMass ceilMass 7 [4328587261,2164293631,2147483647,16842751,1048573,528391,524287,253951,223,31,7] [4328587261,2147483647,16842751,1048573,528391,253951,223] 4328587262 node179 = true := by decide +kernel

private def node162 : Tree := (Tree.step 4311744512 25559299699 4 [7,3,3,13,3,102679,3,29,3,8353,73,3,5,3,3,43,0,3,3,5,3089,3,3,2213,19,3,439,3,0,3,7,3,3,7,5,3,3,179,0,3,11,3,3,105337,5,3,3,5,0,3,181,7,3] [(4328587261,(Tree.step 4328587262 30119524812 4 [7,3,3,13,3,102679,3,29,3,8353,73,3,5,3,439,3,43,3,0,3,3,5,3089,3,3,2213,19,3,5,3,3,0,3,7,3,3,7,5,3,3,179,0,3,73,11,3,3,105337,5,3,0,3,5,7,3,54151,3] [(7482616927,(Tree.step 7482616928 31863642581 4 [7,3,3,13,102679,3,3,8353,73,3,3089,3,3,2213,3,0,7,3,11,3,3,105337,3,5,7,3,54151,3,19,3] [(17314316287,(Tree.step 17314316288 33531428919 4 [3,8353,3,0,3,105337,3,3] [(33285865471,(Tree.step 33285865472 34469921353 4 [31,3] []))]))])),(7541210623,(Tree.step 7541210624 33555994808 4 [7,3,3,13,102679,3,3,8353,73,3,3089,3,0,3,2213,3,73,3,0,7,3,5,3,3,179,11,3,3,105337,3,5,7,3,54151,3,5,3] [(17314316287,(Tree.step 17314316288 35310709909 4 [31,3,3,7,8353,3,3,23,0,3,73,7,3,7,105337,3,3,19,3,23,3,1109] [(33285865471,(Tree.step 33285865472 36298046520 4 [31,3,7,3,23,7,3,7,3,3,19,23,1109] []))])),(33285865471,(Tree.step 33285865472 34446403819 4 [31,7,3] []))])),(17314316287,(Tree.step 17314316288 31525711759 4 [3,8353,3,439,3,5,3,5,3,73,105337,0,3] [(30047467783,(Tree.step 30047467784 30735880181 4 [] []))])),(30047467783,(Tree.step 30047467784 30047467784 4 [] []))])),(7482616927,(Tree.step 7482616928 26576253415 4 [7,3,3,13,102679,3,3,8353,73,3,3089,3,3,2213,3,0,7,3,11,3,3,105337,3,5,3,181,7,3,19] [(17314316287,(Tree.step 17314316288 27726474533 4 [3,8353,3,105337,181] []))])),(7541210623,(Tree.step 7541210624 27991930023 4 [7,3,3,13,102679,3,3,8353,73,3,3089,3,3,2213,3,0,7,3,5,3,3,179,11,3,3,105337,3,5,3,181,7,3,5] [(17314316287,(Tree.step 17314316288 29202479713 4 [3,8353,3,105337,181] []))])),(17314316287,(Tree.step 17314316288 26564808042 4 [3,8353,3,105337,181] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked162 : validate floorMass ceilMass 7 [4311744511,2164293631,2147483647,16842751,1048573,528391,524287,253951,223,31,7] [4311744511,2164293631,2147483647,16842751,1048573,528391,253951,223] 4311744512 node162 = true := by decide +kernel

private def node161 : Tree := (Tree.step 2164293632 21049181190 4 [3,7,3,0,3,13,3,102679,3,3,29,3,8353,73,3,3,5,3,5,3,43,3,0,3,3,5,3,3089,3,13,3,2213,3,19,3,439,3,0,41,3,7,3,5,3,7,3,5,3,5,3,179,3,0,3,3,11,3,3,105337,5,3,9241,3,5,0,3,181] [(4311744511,node162),(4328587261,node179),(7482616927,node185),(7541210623,node187),(17314316287,node189)])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked161 : validate floorMass ceilMass 8 [2164293631,2147483647,16842751,1048573,528391,524287,253951,223,31,7] [2164293631,2147483647,16842751,1048573,528391,253951,223] 2164293632 node161 = true := 
  step_result (lo:=floorMass) (hi:=ceilMass) (S:=[2164293631,2147483647,16842751,1048573,528391,524287,253951,223,31,7]) (O:=[2164293631,2147483647,16842751,1048573,528391,253951,223]) (f:=2164293632) (n:=7) (m:=2164293632) (h:=21049181190) (l:=4) (by decide +kernel) (by decide +kernel) (all_step checked162 (all_step checked179 (all_step checked185 (all_step checked187 (all_step checked189 rfl)))))

private def node160 : Tree := (Tree.step 2147483648 15766954651 4 [3,7,3,0,3,0,3,102679,3,29,3,73,3,5,3,5,3,43,3,0,3,3,5,3,3089,13,3,3,19,3,3,439,3,41,3,7,5,3,7,3,5,3,5,3,3,0,3,41,3,11,3,5,3,9241,3] [(2164293631,node161),(4311744511,node190),(7482616927,node196),(7541210623,node197)])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked160 : validate floorMass ceilMass 9 [2147483647,16842751,1048573,528391,524287,253951,223,31,7] [2147483647,16842751,1048573,528391,253951,223] 2147483648 node160 = true := 
  step_result (lo:=floorMass) (hi:=ceilMass) (S:=[2147483647,16842751,1048573,528391,524287,253951,223,31,7]) (O:=[2147483647,16842751,1048573,528391,253951,223]) (f:=2147483648) (n:=8) (m:=2147483648) (h:=15766954651) (l:=4) (by decide +kernel) (by decide +kernel) (all_step checked161 (all_step checked190 (all_step checked196 (all_step checked197 rfl))))

private def node159 : Tree := (Tree.step 7541210624 15810454172 4 [7,3,102679,3,73,3089,3,3,7,11,3,3,5] [])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked159 : validate floorMass ceilMass 8 [7541210623,2147477503,16842751,1048573,528391,524287,253951,223,31,7] [7541210623,2147477503,16842751,528391,253951] 7541210624 node159 = true := by decide +kernel

private def node155 : Tree := (Tree.step 4311744512 17606461129 4 [7,3,3,13,3,102679,3,29,3,8353,73,3,5,3,3,43,0,3,3,5,3089,3,3,2213,19,3,439,3,0,3,7,3,3,7,11,3,3,105337,5,3,3,29,7,3] [(7541210623,(Tree.step 7541210624 18864854485 4 [7,3,3,13,102679,3,3,8353,73,3,3089,3,3,2213,3,0,7,3,11,3,3,105337,3,29,7,3,5] [(17314316287,(Tree.step 17314316288 19470987653 4 [3,8353,3,105337] []))])),(17314316287,(Tree.step 17314316288 18133297148 4 [3,8353,3,105337] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked155 : validate floorMass ceilMass 8 [4311744511,2147477503,16842751,1048573,528391,524287,253951,223,31,7] [4311744511,2147477503,16842751,528391,253951,223] 4311744512 node155 = true := by decide +kernel

private def node138 : Tree := (Tree.step 2164293632 19911402704 4 [3,7,3,0,3,13,3,102679,3,3,29,3,8353,73,3,3,5,3,5,3,43,3,0,3,3,5,3,3089,3,13,3,2213,3,19,3,439,3,0,41,3,7,3,5,3,7,3,11,3,3,105337,5,3,5,3,29,0,3,181] [(4311744511,(Tree.step 4311744512 24248587554 4 [7,3,3,13,3,102679,3,29,3,8353,73,3,5,3,3,43,0,3,3,5,3089,3,3,2213,19,3,439,3,0,3,7,3,3,7,11,3,3,105337,5,3,3,29,0,3,181,7,3] [(4328587261,(Tree.step 4328587262 28574963198 4 [7,3,3,13,3,102679,3,29,3,8353,73,3,5,3,3,43,0,3,3,5,3089,3,3,2213,19,3,3,0,3,7,3,3,7,11,3,3,105337,5,3,3,29,7,3,54151,3] [(7541210623,(Tree.step 7541210624 31835211055 4 [7,3,3,13,102679,3,3,8353,73,3,3089,3,3,2213,3,0,7,3,11,3,3,105337,3,29,7,3,54151,3,5,3] [(17314316287,(Tree.step 17314316288 33499944683 4 [3,8353,3,0,3,105337,3,3] [(33285865471,(Tree.step 33285865472 34436650938 4 [31,3] []))]))])),(17314316287,(Tree.step 17314316288 29909040803 4 [3,8353,3,5,3,105337,3] []))])),(7541210623,(Tree.step 7541210624 26556471827 4 [7,3,3,13,102679,3,3,8353,73,3,3089,3,3,2213,3,0,7,3,11,3,3,105337,3,29,3,181,7,3,5] [(17314316287,(Tree.step 17314316288 27704944289 4 [3,8353,3,105337,181] []))])),(17314316287,(Tree.step 17314316288 25202533065 4 [3,8353,3,105337,181] []))])),(4328587261,(Tree.step 4328587262 22924295127 4 [7,3,3,13,3,102679,3,29,3,8353,73,3,5,3,3,43,0,3,3,5,3089,3,3,2213,19,3,3,0,3,7,3,3,7,11,3,3,105337,5,3,3,29,54151,3] [(7541210623,(Tree.step 7541210624 25104726213 4 [7,3,3,13,102679,3,3,8353,73,3,3089,3,3,2213,3,0,7,3,11,3,3,105337,3,29,54151,3,5] [(17314316287,(Tree.step 17314316288 26189682736 4 [3,8353,3,105337,3] []))])),(17314316287,(Tree.step 17314316288 23825588626 4 [3,8353,3,105337,3] []))])),(7541210623,(Tree.step 7541210624 21536048784 4 [7,3,3,13,102679,3,3,8353,73,3,3089,3,3,2213,3,0,7,3,11,3,3,105337,3,29,3,181,5] [(17314316287,(Tree.step 17314316288 22329597380 4 [3,8353,3,105337,181] []))])),(17314316287,(Tree.step 17314316288 20587858850 4 [3,8353,3,105337,181] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked138 : validate floorMass ceilMass 8 [2164293631,2147477503,16842751,1048573,528391,524287,253951,223,31,7] [2164293631,2147477503,16842751,528391,253951,223] 2164293632 node138 = true := by decide +kernel

private def node137 : Tree := (Tree.step 17314316288 20631752379 4 [3,8353,3,105337] [])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked137 : validate floorMass ceilMass 7 [17314316287,2147483647,2147477503,16842751,1048573,528391,524287,253951,223,31,7] [17314316287,2147483647,2147477503,16842751,253951,223] 17314316288 node137 = true := by decide +kernel

private def node135 : Tree := (Tree.step 7541210624 21584083236 4 [7,3,3,13,102679,3,3,8353,73,3,3089,3,3,2213,3,0,7,3,11,3,3,105337,3,29,3,5,5] [(17314316287,(Tree.step 17314316288 22381241189 4 [3,8353,3,105337] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked135 : validate floorMass ceilMass 7 [7541210623,2147483647,2147477503,16842751,1048573,528391,524287,253951,223,31,7] [7541210623,2147483647,2147477503,16842751,528391,253951] 7541210624 node135 = true := by decide +kernel

private def node131 : Tree := (Tree.step 4311744512 24306200894 4 [7,3,3,13,3,102679,3,29,3,8353,73,3,5,3,3,43,0,3,3,5,3089,3,3,2213,19,3,439,3,0,3,7,3,3,7,11,3,3,105337,5,3,3,29,3,5,7,3] [(7541210623,(Tree.step 7541210624 26625589505 4 [7,3,3,13,102679,3,3,8353,73,3,3089,3,3,2213,3,0,7,3,11,3,3,105337,3,29,3,5,7,3,5] [(17314316287,(Tree.step 17314316288 27780177888 4 [3,8353,3,105337] []))])),(17314316287,(Tree.step 17314316288 25264774435 4 [3,8353,3,105337] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked131 : validate floorMass ceilMass 7 [4311744511,2147483647,2147477503,16842751,1048573,528391,524287,253951,223,31,7] [4311744511,2147483647,2147477503,16842751,528391,253951,223] 4311744512 node131 = true := by decide +kernel

private def node130 : Tree := (Tree.step 17314316288 29974809889 4 [3,8353,3,439,5,3,105337,181] [])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked130 : validate floorMass ceilMass 6 [17314316287,2164293631,2147483647,2147477503,16842751,1048573,528391,524287,253951,223,31,7] [17314316287,2164293631,2147483647,2147477503,16842751,253951,223] 17314316288 node130 = true := by decide +kernel

private def node127 : Tree := (Tree.step 7541210624 31909734653 4 [7,3,3,13,102679,3,3,8353,73,3,3089,3,3,2213,3,0,7,3,11,3,3,105337,3,29,3,5,3,181,5,3] [(17314316287,(Tree.step 17314316288 33582476174 4 [3,8353,3,0,3,73,105337,181,3] [(33285865471,(Tree.step 33285865472 34523868360 4 [31,3,7,3,3] []))]))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked127 : validate floorMass ceilMass 6 [7541210623,2164293631,2147483647,2147477503,16842751,1048573,528391,524287,253951,223,31,7] [7541210623,2164293631,2147483647,2147477503,16842751,528391,253951] 7541210624 node127 = true := by decide +kernel

private def node115 : Tree := (Tree.step 4328587262 34869369474 4 [7,3,31,3,13,3,3,102679,3,7,29,3,8353,3,73,3,5,3,439,3,43,3,0,3,5,3,5,3,3089,3,0,3,2213,3,73,19,3,5,3,3,0,3,3,7,3,37,3,7,3,11,3,7,3,105337,3,5,3,0,3,29,3,3,5,3,54151,3,23] [(7541210623,(Tree.step 7541210624 39849283125 4 [7,3,31,3,13,3,102679,3,7,3,8353,3,73,3,23,3089,3,0,3,2213,3,73,3,0,3,7,3,37,11,3,7,3,105337,3,3,29,3,3,5,3,54151,3,23,5,3] [(17314316287,(Tree.step 17314316288 42492454096 4 [31,3,3,7,8353,3,3,23,0,3,73,7,105337,3,3,3,3,23,3,1109] [(33285865471,(Tree.step 33285865472 44010940420 4 [31,3,7,3,23,7,3,3,3,23,1109] []))])),(33285865471,(Tree.step 33285865472 41181773184 4 [31,3,7,3,23,3,37,7,3,3,3,23] []))])),(17314316287,(Tree.step 17314316288 36876554264 4 [31,3,3,7,8353,3,3,23,439,3,5,3,0,3,73,5,3,7,105337,3,0,3,3,3,23,1109] [(30047467783,(Tree.step 30047467784 36079987118 4 [31,3,7,3,23,0,3,73,3,3,23,1109] [(33285865471,(Tree.step 33285865472 37233088625 4 [31,3,7,3,23,3,3,23,1109] []))])),(33285865471,(Tree.step 33285865472 38014814681 4 [31,3,7,3,23,7,3,3,3,23,1109] []))])),(30047467783,(Tree.step 30047467784 34052571023 4 [0,3,73] [(33285865471,(Tree.step 33285865472 35077881428 4 [31,3,7,3,23,3,37,3,3,23] []))])),(33285865471,(Tree.step 33285865472 35885384475 4 [31,3,7,3,23,3,37,7,3,3,3,23] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked115 : validate floorMass ceilMass 6 [4328587261,2164293631,2147483647,2147477503,16842751,1048573,528391,524287,253951,223,31,7] [4328587261,2147483647,2147477503,16842751,528391,253951,223] 4328587262 node115 = true := by decide +kernel

private def node91 : Tree := (Tree.step 4311744512 36785485004 4 [7,3,31,3,13,3,3,102679,3,7,29,3,8353,3,73,3,23,5,3,439,3,43,3,0,3,5,3,5,3,3089,3,0,3,2213,3,73,19,3,5,3,439,3,0,3,3,7,3,37,3,7,3,11,3,7,3,105337,3,5,3,0,3,29,3,3,5,3,0,3,181,3,7,3,19] [(4328587261,(Tree.step 4328587262 47034503176 4 [7,3,31,3,13,3,3,102679,3,7,29,3,8353,3,73,3,23,5,3,439,3,43,3,0,3,5,3,5,3,3089,3,0,3,2213,3,73,19,3,5,3,3,0,3,3,7,3,37,3,7,3,11,3,7,3,105337,3,5,3,0,3,29,3,3,5,3,7,3,19,54151,3,23] [(7541210623,(Tree.step 7541210624 55988322795 4 [7,3,31,3,13,3,102679,3,7,3,8353,3,73,3,23,3089,3,0,3,2213,3,73,3,0,3,7,3,37,11,3,7,3,105337,3,3,29,3,3,5,3,7,3,19,54151,3,23,5,3] [(17314316287,(Tree.step 17314316288 61050237995 4 [31,3,3,7,8353,3,3,23,0,3,73,7,105337,3,3,3,19,3,23,3,17,1109] [(33285865471,(Tree.step 33285865472 64063038925 4 [31,3,7,3,23,7,3,3,3,19,23,17,1109] []))])),(33285865471,(Tree.step 33285865472 58511903656 4 [31,3,7,3,23,3,37,7,3,3,3,19,23] []))])),(17314316287,(Tree.step 17314316288 50555930374 4 [31,3,3,7,8353,3,3,23,439,3,5,3,0,3,73,5,3,7,105337,3,0,3,3,19,3,23,1109] [(30047467783,(Tree.step 30047467784 50125844493 4 [31,3,7,3,23,0,3,73,3,3,19,23,1109] [(33285865471,(Tree.step 33285865472 52252551320 4 [31,3,7,3,23,3,3,19,23,1109] []))])),(33285865471,(Tree.step 33285865472 52604597253 4 [31,3,7,3,23,7,3,3,3,19,23,1109] []))])),(30047467783,(Tree.step 30047467784 46488377815 4 [31,3,7,3,23,0,3,73,3,37,3,3,19,23] [(33285865471,(Tree.step 33285865472 48312012934 4 [31,3,7,3,23,3,37,3,3,19,23] []))])),(33285865471,(Tree.step 33285865472 48802722576 4 [31,3,7,3,23,3,37,7,3,3,3,19,23] []))])),(7541210623,(Tree.step 7541210624 42044162186 4 [7,3,31,3,13,3,102679,3,7,3,8353,3,73,3,23,3089,3,0,3,2213,3,73,3,0,3,7,3,37,11,3,7,3,105337,3,3,29,3,3,5,3,3,181,3,7,3,19,5,3] [(17314316287,(Tree.step 17314316288 44835810965 4 [31,3,3,7,8353,3,3,23,0,3,73,7,105337,3,3,3,181,3,19,3,1109] [(33285865471,(Tree.step 33285865472 46439759888 4 [31,3,7,3,23,7,3,3,3,3,19,1109] []))])),(33285865471,(Tree.step 33285865472 43451458669 4 [31,3,7,3,23,3,37,7,3,3,3,3,19] []))])),(17314316287,(Tree.step 17314316288 38904873332 4 [31,3,3,7,8353,3,3,23,439,3,5,3,0,3,73,5,3,7,105337,3,0,3,3,181,3,19,1109] [(30047467783,(Tree.step 30047467784 38177216040 4 [31,3,7,3,23,0,3,73,3,3,3,19,1109] [(33285865471,(Tree.step 33285865472 39398516577 4 [31,3,7,3,23,3,3,3,19,1109] []))])),(33285865471,(Tree.step 33285865472 40106855880 4 [31,3,7,3,23,7,3,3,3,3,19,1109] []))])),(30047467783,(Tree.step 30047467784 36030066705 4 [31,3,7,3,23,0,3,73,3,37,3,3,3,19] [(33285865471,(Tree.step 33285865472 37115900850 4 [31,3,7,3,23,3,37,3,3,3,19] []))])),(33285865471,(Tree.step 33285865472 37858270252 4 [31,3,7,3,23,3,37,7,3,3,3,3,19] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked91 : validate floorMass ceilMass 6 [4311744511,2164293631,2147483647,2147477503,16842751,1048573,528391,524287,253951,223,31,7] [4311744511,2164293631,2147483647,2147477503,16842751,528391,253951,223] 4311744512 node91 = true := by decide +kernel

private def node90 : Tree := (Tree.step 2164293632 28634990054 4 [3,7,3,0,3,13,3,102679,3,3,29,3,8353,73,3,3,5,3,5,3,43,3,0,3,3,5,3,3089,3,13,3,2213,3,19,3,439,3,0,41,3,7,3,5,3,7,3,11,3,3,105337,5,3,5,3,29,9241,3,5,0,3,181] [(4311744511,node91),(4328587261,node115),(7541210623,node127),(17314316287,node130)])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked90 : validate floorMass ceilMass 7 [2164293631,2147483647,2147477503,16842751,1048573,528391,524287,253951,223,31,7] [2164293631,2147483647,2147477503,16842751,528391,253951,223] 2164293632 node90 = true := 
  step_result (lo:=floorMass) (hi:=ceilMass) (S:=[2164293631,2147483647,2147477503,16842751,1048573,528391,524287,253951,223,31,7]) (O:=[2164293631,2147483647,2147477503,16842751,528391,253951,223]) (f:=2164293632) (n:=6) (m:=2164293632) (h:=28634990054) (l:=4) (by decide +kernel) (by decide +kernel) (all_step checked91 (all_step checked115 (all_step checked127 (all_step checked130 rfl))))

private def node89 : Tree := (Tree.step 2147483648 19952456322 4 [3,7,3,3,0,3,13,0,3,102679,3,3,29,3,8353,73,3,3,5,3,5,3,43,3,0,3,3,5,3,3089,3,13,3,2213,3,19,3,3,439,3,0,41,3,7,3,5,3,7,41,3,11,3,3,105337,5,3,5,3,29,9241,3,5] [(2164293631,node90),(4311744511,node131),(7541210623,node135),(17314316287,node137)])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked89 : validate floorMass ceilMass 8 [2147483647,2147477503,16842751,1048573,528391,524287,253951,223,31,7] [2147483647,2147477503,16842751,528391,253951,223] 2147483648 node89 = true := 
  step_result (lo:=floorMass) (hi:=ceilMass) (S:=[2147483647,2147477503,16842751,1048573,528391,524287,253951,223,31,7]) (O:=[2147483647,2147477503,16842751,528391,253951,223]) (f:=2147483648) (n:=7) (m:=2147483648) (h:=19952456322) (l:=4) (by decide +kernel) (by decide +kernel) (all_step checked90 (all_step checked131 (all_step checked135 (all_step checked137 rfl))))

private def node88 : Tree := (Tree.step 2147477504 14865994737 4 [0,3,7,3,0,3,0,3,102679,3,29,3,73,3,5,5,3,3,0,3,3,3089,13,3,3,19,3,3,439,3,41,3,7,5,3,41,3,11,3,5,5,3] [(2147483647,node89),(2164293631,node138),(4311744511,node155),(7541210623,node159)])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked88 : validate floorMass ceilMass 9 [2147477503,16842751,1048573,528391,524287,253951,223,31,7] [2147477503,16842751,528391,253951,223] 2147477504 node88 = true := 
  step_result (lo:=floorMass) (hi:=ceilMass) (S:=[2147477503,16842751,1048573,528391,524287,253951,223,31,7]) (O:=[2147477503,16842751,528391,253951,223]) (f:=2147477504) (n:=8) (m:=2147477504) (h:=14865994737) (l:=4) (by decide +kernel) (by decide +kernel) (all_step checked89 (all_step checked138 (all_step checked155 (all_step checked159 rfl))))

private def node87 : Tree := (Tree.step 372370983 12288242440 4 [233,3,0,3,7,3,239,3,0,3,7,3,0,3,102679,3,13,3,29,3,73,5,3,13,3,5,3,7,3,5,3,17,3,5,3,0,3,37,3,29,3,3089,3,7,3,13,3,13,3,5,3,19,3,11,3,439,3,83,3,41,3,7,3,11,3,5,3,5,3,0,3,5,3,11,3,5,3,17,3,6917,3,0,7,3,41,3,11,3,5] [(2147477503,node88),(2147483647,node160),(2164293631,node198),(4311744511,node219),(7482616927,node222),(7541210623,node223)])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked87 : validate floorMass ceilMass 10 [16842751,1048573,528391,524287,253951,223,31,7] [16842751,1048573,528391,253951,223] 16842752 node87 = true := 
  step_result (lo:=floorMass) (hi:=ceilMass) (S:=[16842751,1048573,528391,524287,253951,223,31,7]) (O:=[16842751,1048573,528391,253951,223]) (f:=16842752) (n:=9) (m:=372370983) (h:=12288242440) (l:=4) (by decide +kernel) (by decide +kernel) (all_step checked88 (all_step checked160 (all_step checked198 (all_step checked219 (all_step checked222 (all_step checked223 rfl))))))

private def node86 : Tree := (Tree.step 16113902 435075358 3 [3,31,3,7,3,0,3,11,3,23,3,41,3,743,3,3,223,3,11,5,3,0,3,3,11,3,5,139,3,5,3,3,0,3,577,3,3,0,5,3,83,3,13,3,3257,3,5,3,5,3,13,3] [(16842751,node87),(32505727,node224),(116916223,node226),(261061627,node228)])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked86 : validate floorMass ceilMass 11 [1048573,528391,524287,253951,223,31,7] [1048573,528391,253951,223] 1048574 node86 = true := 
  step_result (lo:=floorMass) (hi:=ceilMass) (S:=[1048573,528391,524287,253951,223,31,7]) (O:=[1048573,528391,253951,223]) (f:=1048574) (n:=10) (m:=16113902) (h:=435075358) (l:=3) (by decide +kernel) (by decide +kernel) (all_step checked87 (all_step checked224 (all_step checked226 (all_step checked228 rfl))))

private def node85 : Tree := (Tree.step 984509 26581749 3 [3,7,3,47,3,29,3,13,3,0,3,0,3,7,3,5,3,17,3,3,17,3,5,3,587,3,0,3,0,3,5,3,0,11,3,29,3,83] [(1048573,node86),(2113567,node229),(8126431,node250),(16777183,node258),(16842751,node260)])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked85 : validate floorMass ceilMass 12 [528391,524287,253951,223,31,7] [528391,524287,253951,223] 528392 node85 = true := 
  step_result (lo:=floorMass) (hi:=ceilMass) (S:=[528391,524287,253951,223,31,7]) (O:=[528391,524287,253951,223]) (f:=528392) (n:=11) (m:=984509) (h:=26581749) (l:=3) (by decide +kernel) (by decide +kernel) (all_step checked86 (all_step checked229 (all_step checked250 (all_step checked258 (all_step checked260 rfl)))))

private def node84 : Tree := (Tree.step 524288 7220791 2 [3,7,3,3,29,3,13,0,3,0,3,3,5,3,5,3,17,3,587,3,0,3,5] [(528391,node85),(1048573,node261),(2113567,node268)])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked84 : validate floorMass ceilMass 13 [524287,253951,223,31,7] [524287,253951,223] 524288 node84 = true := 
  step_result (lo:=floorMass) (hi:=ceilMass) (S:=[524287,253951,223,31,7]) (O:=[524287,253951,223]) (f:=524288) (n:=12) (m:=524288) (h:=7220791) (l:=2) (by decide +kernel) (by decide +kernel) (all_step checked85 (all_step checked261 (all_step checked268 rfl)))

private def node70 : Tree := (Tree.step 507902 6674318 2 [0,3,7,3,3,29,3,13,0,3,0,3,3,5,3,5,3,17,17,3,19] [(524287,(Tree.step 1064526 26613158 3 [7,3,47,3,3,13,3,0,0,3,7,3,5,3,17,3,3,17,3,5,3,19,3,7,3,5,3,0] [(2113567,(Tree.step 2144765 57908664 3 [3,47,3,31,13,3,0,3,3,7,3,41,3,3,17,3,5,17,3,5,3,139,19,3,7,3,5,3,0,3,47,3,5,3] [(16777183,(Tree.step 16777184 66396698 3 [3,31,0,3,3,41,3,5,3,3,11,139,3,3,83,5,3,5] [(16842751,(Tree.step 16842752 83507542 3 [31,3,3,11,3,41,3,3,223,5,3,3,11,139,3,3,83,5,3,17,5,3,23,3] []))])),(16842751,(Tree.step 16842752 71274301 3 [31,3,3,11,3,41,3,3,223,5,3,3,11,139,3,3,83,3,5,5,3,17,23,3] []))])),(16777183,(Tree.step 16777184 28416188 3 [3,0,3] [(16842751,(Tree.step 16842752 32910472 3 [3,5,3,139,3] []))])),(16842751,(Tree.step 16842752 30681389 3 [3,5,3,139] []))])),(528391,(Tree.step 1047999 26199978 3 [3,7,3,47,3,29,3,13,3,0,3,0,3,7,3,5,3,17,3,3,17,3,5,3,19,3,7,11,3,29,3,83] [(2113567,(Tree.step 2113568 56125378 3 [3,47,3,31,13,3,0,3,3,7,3,41,3,3,17,3,5,17,3,5,3,139,19,3,7,3,29,3,83,3,47,3,5,3] [(16842751,(Tree.step 16842752 68770392 3 [31,3,3,11,3,41,3,3,223,5,3,3,11,139,3,3,83,83,3,13,5,3,17,23,3] []))])),(16842751,(Tree.step 16842752 30173443 3 [3,5,3,139,83] []))])),(2113567,(Tree.step 2113568 8847319 2 [3,47,13,3,3,7,3,17,17,3,19,3,47,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked70 : validate floorMass ceilMass 13 [507901,253951,223,31,7] [507901,223] 507902 node70 = true := by decide +kernel

private def node55 : Tree := (Tree.step 984484 24612119 3 [3,7,3,47,3,29,3,13,3,0,3,0,3,7,3,5,3,17,3,3,17,3,5,3,587,3,0,3,3,5,3,7,3] [(2113567,(Tree.step 2113568 49758001 3 [3,47,3,31,13,3,0,3,3,7,3,41,3,3,17,3,5,17,3,5,3,139,3,0,3,0,3,7,3,5,47,3,5,3] [(8126431,(Tree.step 8126432 64351431 3 [47,3,31,3,0,3,7,3,41,3,3,5,3,5,3,11,139,3,7,3,5,3,5,3,0,3] [(16252861,(Tree.step 16252862 75409837 3 [3,31,3,0,3,11,3,41,3,3,223,5,3,3,11,139,3,3,5,3,5,3,17,37,3] [(16842751,(Tree.step 16842752 97096881 3 [31,3,3,11,3,41,3,3,223,5,3,3,11,139,3,5,3,5,3,17,37,3,23,3] []))])),(16842751,(Tree.step 16842752 80511188 3 [31,3,3,11,3,41,3,3,223,5,3,3,11,139,3,5,3,5,3,17,3,0,23,3] [(65011447,(Tree.step 65011448 84102709 3 [3,11,3,223,3,17,3] []))]))])),(16842751,(Tree.step 16842752 60009899 3 [31,3,3,41,3,5,3,3,11,139,3,0,5,5,3,23] [(32505727,(Tree.step 32505728 64089842 3 [31,3,41,3,3,11,3,5,3,23] []))])),(32505727,(Tree.step 32505728 52748541 3 [31,3,41,3,5,3] []))])),(8126431,(Tree.step 8126432 28004785 3 [47,3,3,0,7,3,3,5,7,3,0] [(16252861,(Tree.step 16252862 30077830 3 [3,0,3,5,3,139,3] [(16842751,(Tree.step 16842752 34982960 3 [31,3,3,41,3,5,3,139,5,37,23] []))])),(16842751,(Tree.step 16842752 32400055 3 [3,5,3,139] []))])),(16842751,(Tree.step 16842752 28231246 3 [3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked55 : validate floorMass ceilMass 13 [263167,253951,223,31,7] [263167,253951,223] 263168 node55 = true := by decide +kernel

private def node54 : Tree := (Tree.step 253952 3945499 2 [3,0,3,7,0,3,29,3,3,0,3,0,13,3,5,3,3,5,3,17,0,3,587] [(263167,node55),(507901,node70),(524287,node84),(528391,node270),(2113567,node273)])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked54 : validate floorMass ceilMass 14 [253951,223,31,7] [253951,223] 253952 node54 = true := 
  step_result (lo:=floorMass) (hi:=ceilMass) (S:=[253951,223,31,7]) (O:=[253951,223]) (f:=253952) (n:=13) (m:=253952) (h:=3945499) (l:=2) (by decide +kernel) (by decide +kernel) (all_step checked55 (all_step checked70 (all_step checked84 (all_step checked270 (all_step checked273 rfl)))))

private def node53 : Tree := (Tree.step 16842752 25362008 3 [3] [])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked53 : validate floorMass ceilMass 13 [16842751,131071,223,31,7] [16842751,131071,223,31] 16842752 node53 = true := by decide +kernel

private def node51 : Tree := (Tree.step 14157824 21835620 3 [3,0,3,71] [(16842751,(Tree.step 16842752 25152116 3 [3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked51 : validate floorMass ceilMass 13 [14157823,131071,223,31,7] [14157823,131071] 14157824 node51 = true := by decide +kernel

private def node47 : Tree := (Tree.step 8126402 22979285 3 [47,3,3,0,7,3,3,5,0] [(16252801,(Tree.step 16252802 24484400 3 [3,0,3] [(16842751,(Tree.step 16842752 28409059 3 [3] []))])),(16842751,(Tree.step 16842752 26552559 3 [3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked47 : validate floorMass ceilMass 13 [8126401,131071,223,31,7] [8126401,223] 8126402 node47 = true := by decide +kernel

private def node43 : Tree := (Tree.step 4194272 28231462 3 [3,47,3,13,3,0,3,7,3,3,23,1777,3,3,1607,17,3,3,5,3,0,23,3,7,3] [(14157823,(Tree.step 14157824 28224165 3 [3,0,3,3] [(16842751,(Tree.step 16842752 33089273 3 [3,5] []))])),(16842751,(Tree.step 16842752 32681155 3 [3,3,7,5,3,139,3,5] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked43 : validate floorMass ceilMass 13 [4194271,131071,223,31,7] [4194271,223,31] 4194272 node43 = true := by decide +kernel

private def node37 : Tree := (Tree.step 4095038 28416865 3 [3,47,3,13,3,0,3,7,3,17,3,3,5,0,3,71,17,3] [(4194271,(Tree.step 4194272 38980948 3 [3,47,3,31,13,3,0,3,3,7,3,41,3,17,3,5,3,5,3,139,17,3,5,7,3,0] [(16842751,(Tree.step 16842752 46394442 3 [31,3,3,41,3,5,3,139,5,0,23] [(33554167,(Tree.step 33554168 48898541 3 [31,3,41,3,23] []))])),(33554167,(Tree.step 33554168 40880641 3 [31,3,41,3] []))])),(16842751,(Tree.step 16842752 32911313 3 [3,5,3,139,5] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked37 : validate floorMass ceilMass 13 [4095037,131071,223,31,7] [4095037,131071,223] 4095038 node37 = true := by decide +kernel

private def node36 : Tree := (Tree.step 16842752 49031956 3 [31,3,3,41,3,3,7,3,5,3,139,3,5,3,29,5,3,23] [])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked36 : validate floorMass ceilMass 12 [16842751,2113567,131071,223,31,7] [16842751,2113567,131071,223,31] 16842752 node36 = true := by decide +kernel

private def node34 : Tree := (Tree.step 14157824 43089230 3 [3,31,0,3,3,41,3,71,3,5,3,5] [(16842751,(Tree.step 16842752 51841457 3 [31,3,3,41,3,3,5,3,5,23] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked34 : validate floorMass ceilMass 12 [14157823,2113567,131071,223,31,7] [14157823,2113567,131071] 14157824 node34 = true := by decide +kernel

private def node30 : Tree := (Tree.step 8126402 47369295 3 [47,3,31,3,0,3,7,3,41,3,3,5,5,3,139,3,5,3,0,3] [(16252801,(Tree.step 16252802 53620430 3 [3,31,0,3,3,41,3,5,3,139,5,3,23] [(16842751,(Tree.step 16842752 66360670 3 [31,3,3,41,3,5,3,3,11,139,3,5,3,23,3,23] []))])),(16842751,(Tree.step 16842752 57643613 3 [31,3,3,41,3,5,3,139,5,3,3,23] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked30 : validate floorMass ceilMass 12 [8126401,2113567,131071,223,31,7] [8126401,2113567,223] 8126402 node30 = true := by decide +kernel

private def node22 : Tree := (Tree.step 4194272 65469886 3 [3,47,3,31,13,3,0,3,3,7,3,41,3,3,23,3,19,1777,3,7,3,3,1607,3,17,3,5,3,3,5,3,11,139,3,3,0,3,5,23,3,5,3,47,3,5,3,7,3,0] [(14157823,(Tree.step 14157824 73148388 3 [3,31,3,0,3,11,3,41,3,3,223,5,3,17,3,0,3,5,3] [(16842751,(Tree.step 16842752 95609633 3 [31,3,3,11,3,41,3,3,223,5,3,17,0,3,5,3,23,3] [(33554167,(Tree.step 33554168 106890151 3 [31,3,3,11,41,3,3,223,3,17,3,23,3,17] []))])),(33554167,(Tree.step 33554168 80136301 3 [31,3,3,11,41,3,3,223,3,17,3,17] []))])),(16842751,(Tree.step 16842752 82145844 3 [31,3,3,11,3,41,3,3,223,3,19,7,3,3,19,5,3,3,11,139,3,3,5,5,3,5,3,17,0,3,23,3] [(33554167,(Tree.step 33554168 89719925 3 [31,3,3,11,41,3,3,223,19,3,19,3,11,3,5,3,3,17,23,3,17] []))])),(33554167,(Tree.step 33554168 70569639 3 [31,3,3,11,41,3,3,223,19,3,19,3,11,3,5,3,3,17,17] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked22 : validate floorMass ceilMass 12 [4194271,2113567,131071,223,31,7] [4194271,2113567,223,31] 4194272 node22 = true := by decide +kernel

private def node3 : Tree := (Tree.step 4095038 66400121 3 [3,47,3,31,13,3,0,3,3,7,3,41,3,17,3,5,3,3,5,3,11,139,3,0,3,71,3,5,47,3,5,3,17,3,5,3] [(4194271,(Tree.step 5945113 160518056 3 [47,3,31,3,7,3,0,3,11,3,7,3,41,3,743,3,223,3,17,3,5,3,0,3,5,3,11,3,139,3,5,3,5,3,17,3,17,3,5,3,7,7,3,0,3,229] [(16842751,(Tree.step 16842752 266464131 3 [31,3,7,3,11,3,3,41,3,743,3,223,3,5,3,0,3,3,11,3,5,139,3,5,3,5,3,17,3,5,3,7,3,0,3,229,23,3,0] [(33554167,(Tree.step 33554168 366948780 3 [31,3,7,3,3,11,3,23,41,3,743,3,3,223,3,11,3,0,3,11,3,5,3,5,3,3,17,3,5,3,7,3,23,3,0,3,17,3,5] [(116916223,(Tree.step 116916224 411481931 3 [7,3,3,23,743,3,3,11,3,5,7,3,0,3,3,5,5] [(134742007,(Tree.step 134742008 459913171 3 [3,3,23,743,3,3,11,3,5,3,5,5,0] [(269484013,(Tree.step 269484014 488671373 3 [23,3,11,5,3] []))]))])),(134742007,(Tree.step 134742008 404979782 3 [3,3,23,743,3,3,11,3,5,3,3,5,3,5,0] [(269484013,(Tree.step 269484014 427113029 3 [23,3,11,5] []))]))])),(116916223,(Tree.step 116916224 289191632 3 [7,3,3,23,743,3,3,11,3,5,7,3,229,3,0,3,5] [(134742007,(Tree.step 134742008 312305022 3 [3,3,23,743,3,3,11,3,5,3,3,5,0] [(269484013,(Tree.step 269484014 325304878 3 [23,3,11,5] []))]))])),(134742007,(Tree.step 134742008 285964838 3 [3,3,23,743,3,3,11,3,5,3,3,5,3,3,0] [(269484013,(Tree.step 269484014 296826189 3 [23,3,11,5] []))]))])),(33554167,(Tree.step 33554168 195082728 3 [31,3,7,3,11,3,41,3,743,3,223,3,3,0,11,3,3,5,3,17,3,3,7,17,3] [(116916223,(Tree.step 116916224 207932727 3 [7,3,743,3,3,7,3] []))])),(116916223,(Tree.step 116916224 169117573 3 [7,3,743,3,3,7,229] []))])),(16842751,(Tree.step 16842752 83512583 3 [31,3,3,11,3,41,3,3,223,5,3,3,11,139,3,3,0,3,5,5,3,17,5,3,23,3] [(67108351,(Tree.step 67108352 87256940 3 [3,11,3,223,17,3] []))]))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked3 : validate floorMass ceilMass 12 [4095037,2113567,131071,223,31,7] [4095037,2113567,131071,223] 4095038 node3 = true := by decide +kernel

private def node2 : Tree := (Tree.step 2113568 41485889 3 [3,47,3,31,13,3,0,3,3,7,3,41,3,1567,3,23,3,3,1777,3,7,0,3,1607,3,3,17,3,5,17,3,5,3,139,5,3,0,3,3,23,3,5,0,3,71,3,0,3,29,47,3,5,3] [(4095037,node3),(4194271,node22),(8126401,node30),(14157823,node34),(16842751,node36)])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked2 : validate floorMass ceilMass 13 [2113567,131071,223,31,7] [2113567,131071,223,31] 2113568 node2 = true := 
  step_result (lo:=floorMass) (hi:=ceilMass) (S:=[2113567,131071,223,31,7]) (O:=[2113567,131071,223,31]) (f:=2113568) (n:=12) (m:=2113568) (h:=41485889) (l:=3) (by decide +kernel) (by decide +kernel) (all_step checked3 (all_step checked22 (all_step checked30 (all_step checked34 (all_step checked36 rfl)))))

private def node1 : Tree := (Tree.step 889713 22242841 3 [3,7,3,47,3,29,3,13,3,0,3,0,3,7,3,13,3,1567,3,23,3,37,3,1777,3,0,3,1607,3,5,3,17,3,5,3,17,3,5,3,5,3,0,3,23,3,13,3,0,3,71,0,3] [(2113567,node2),(4095037,node37),(4194271,node43),(8126401,node47),(14157823,node51),(16842751,node53)])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked1 : validate floorMass ceilMass 14 [131071,223,31,7] [131071,223,31] 131072 node1 = true := 
  step_result (lo:=floorMass) (hi:=ceilMass) (S:=[131071,223,31,7]) (O:=[131071,223,31]) (f:=131072) (n:=13) (m:=889713) (h:=22242841) (l:=3) (by decide +kernel) (by decide +kernel) (all_step checked2 (all_step checked37 (all_step checked43 (all_step checked47 (all_step checked51 (all_step checked53 rfl))))))

private def node0 : Tree := (Tree.step 114242 2170596 2 [0,3,0,3,7,3,0,3,29,3,7,3,0,3,0,3,0,3,13,3,19,3,7,3,37,3,13,3,5,3,7,3,5,3,5,3,7,3] [(131071,node1),(253951,node54),(263167,node274),(524287,node352),(528391,node365),(2113567,node367)])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
private theorem checked0 : validate floorMass ceilMass 15 [223,31,7] [223,31] 608 node0 = true := 
  step_result (lo:=floorMass) (hi:=ceilMass) (S:=[223,31,7]) (O:=[223,31]) (f:=608) (n:=14) (m:=114242) (h:=2170596) (l:=2) (by decide +kernel) (by decide +kernel) (all_step checked1 (all_step checked54 (all_step checked274 (all_step checked352 (all_step checked365 (all_step checked367 rfl))))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
theorem reject {Y : Finset ℕ} (model : Model Y need target)
    (state : Known Y {223,31,7} {223,31}) (after : ∀p∈Y\{223,31,7},608≤p) : False := by
  have lb : floorMass≤need := by decide +kernel
  have ub : target≤ceilMass := by decide +kernel
  have outer : Model Y floorMass ceilMass :=
    ⟨model.rules,model.odd,lb.trans model.low,fun S hs => (model.high S hs).trans_le ub⟩
  apply sound outer 15 [223,31,7] [223,31] 608 node0 _ _ checked0
  · simpa using state
  · simpa using after

end OMA.Weight257Check1201

/- The X source at index 1280 has no support in its allowed mass interval.
The 72 states below use the public Weight257Window certificate checker. -/
namespace OMA.Weight257Check1280
open Finset Weight257Window

def target : ℚ := (257:ℚ)^1280/2^((257^1280:ℕ).log2)
def need : ℚ := target*((2:ℚ)^64/(2^64+1))
private def floorMass : ℚ := 1148239004293515698849519/1000000000000000000000000
private def ceilMass : ℚ := 574119502146757849455883/500000000000000000000000


private def node2 : Tree := (Tree.step 24586 467148 2 [7,3,0,3,3,11,3,0,7,3,17,3,5,3,13,3,7,3,181,3,7,3] [(131071,(Tree.step 131072 635533 2 [3,0,3,0,3,7,3,0,3,13,7,3,3,19,11,3] [(263167,(Tree.step 263168 786503 2 [0,3,3,0,13,3,19,3,107] [(524287,(Tree.step 524288 914542 2 [3,0,3,107] [(528391,(Tree.step 528392 1061171 2 [3,29,3,3,5,3,13,3,0,11] [(1048573,(Tree.step 1048574 1102495 2 [3,29,3,3,11] []))]))])),(528391,(Tree.step 528392 914047 2 [3] []))])),(524287,(Tree.step 524288 738698 2 [3,0] [(528391,(Tree.step 528392 854894 2 [] []))])),(528391,(Tree.step 528392 738347 2 [] []))])),(263167,(Tree.step 263168 569528 2 [0,3,3,0,13,3,19,107] [(524287,(Tree.step 524288 657794 2 [3,0,107] [(528391,(Tree.step 528392 755906 2 [] []))])),(528391,(Tree.step 528392 657515 2 [] []))]))])

private def node19 : Tree := (Tree.step 263168 973777 2 [0,3,3,0,13,3,3,5,17,3,0,107] [(524221,(Tree.step 524222 1051938 2 [0,3,3,0,3,5,17,3,13,107,17] [(524287,(Tree.step 524288 1235226 2 [3,3,29,0,3,3,5,17,3,13,107,3,17,0] [(528391,(Tree.step 528392 1452481 2 [3,29,3,3,5,3,13,3,17,0,11] [(1048573,(Tree.step 1048574 1525339 2 [3,29,3,3,3,11] []))])),(1048573,(Tree.step 1048574 1291577 2 [3,29,3,3,3] []))])),(528391,(Tree.step 528392 1234390 2 [3,29,3,3,5,3,13,3,17,11] []))])),(524287,(Tree.step 524288 1136080 2 [3,3,29,0,3,3,5,17,3,13,3,107,3,0] [(528391,(Tree.step 528392 1325811 2 [3,29,3,3,5,3,13,3,3,0,11] [(1048573,(Tree.step 1048574 1386250 2 [3,29,3,3,3,11] []))])),(1048573,(Tree.step 1048574 1183574 2 [3,29,3,3,3] []))])),(528391,(Tree.step 528392 1135373 2 [3,29,3,3,5,3,13,3,3,11] []))])

private def node17 : Tree := (Tree.step 131072 690937 2 [3,0,3,0,3,7,3,0,3,13,7,3,0,3,5,3,17,11,3] [(262111,(Tree.step 262112 780375 2 [3,0,0,3,3,0,13,3,3,17,11,3,0] [(263167,node19),(524221,(Tree.step 524222 834377 2 [0,3,0,17,3] [(524287,(Tree.step 524288 974349 2 [3,0,3,5,17] [(528391,(Tree.step 528392 1136093 2 [3,29,3,3,5,3,13,17,0,11] [(1048573,(Tree.step 1048574 1183588 2 [3,29,3,3,11] []))]))])),(528391,(Tree.step 528392 973787 2 [3,5] []))])),(524287,(Tree.step 524288 906923 2 [3,0,17] [(528391,(Tree.step 528392 1051679 2 [3,3,5,13,3,0] [(1048573,(Tree.step 1048574 1092252 2 [3,29,3,3,11] []))]))])),(528391,(Tree.step 528392 906436 2 [] []))])),(263167,(Tree.step 263168 847792 2 [0,3,3,0,13,3,3,17,3,107] [(524287,(Tree.step 524288 978933 2 [3,0,3,5,17,107] [(528391,(Tree.step 528392 1128907 2 [3,29,3,3,5,0,3,13,3,0,11] [(1048447,(Tree.step 1048448 1172439 2 [3,29,3,3,13,3,0,11] [(1048573,(Tree.step 1048574 1219456 2 [3,29,3,3,3,11] []))])),(1048573,(Tree.step 1048574 1172433 2 [3,29,3,3,3,11] []))]))])),(528391,(Tree.step 528392 978407 2 [3,5] []))])),(524287,(Tree.step 524288 796664 2 [3,0,17] [(528391,(Tree.step 528392 915615 2 [3] []))])),(528391,(Tree.step 528392 796288 2 [] []))])

private def node50 : Tree := (Tree.step 262112 566003 2 [3,0,0,3,3,0,13,3,3,17,0] [(263167,(Tree.step 263168 690638 2 [0,3,3,0,13,3,17,0,107] [(524221,(Tree.step 524222 732601 2 [0,3,0,17,107] [(524287,(Tree.step 524288 847812 2 [3,0,17,107] [(528391,(Tree.step 528392 978432 2 [3,5] []))])),(528391,(Tree.step 528392 847386 2 [] []))])),(524287,(Tree.step 524288 796299 2 [3,0,17,107] [(528391,(Tree.step 528392 915169 2 [3] []))])),(528391,(Tree.step 528392 795923 2 [] []))])),(524221,(Tree.step 524222 596680 2 [0,3,0,17] [(524287,(Tree.step 524288 690951 2 [3,0,17] [(528391,(Tree.step 528392 796306 2 [] []))])),(528391,(Tree.step 528392 690644 2 [] []))])),(524287,(Tree.step 524288 653502 2 [3,0,17] [(528391,(Tree.step 528392 750693 2 [] []))])),(528391,(Tree.step 528392 653227 2 [] []))])



private def total : Tree := (Tree.step 4468 58094 1 [0,3,7,3,0,3,5,3,17,3] [(8191,(Tree.step 9831 186799 2 [3,7,3,0,0,3,11,3,7,3,17,3,5,3,0,3,7,3] [(16381,node2),(16447,(Tree.step 24439 513230 2 [7,3,0,3,3,11,3,0,7,3,17,3,5,3,13,3,7,3,3,7,3,0,7,3,5,3] [(131071,node17),(262111,node50),(263167,(Tree.step 263168 619651 2 [0,3,3,0,13,3,3,17,107] [(524287,(Tree.step 524288 710018 2 [3,0,17,107] [(528391,(Tree.step 528392 810376 2 [] []))])),(528391,(Tree.step 528392 709720 2 [] []))]))])),(131071,(Tree.step 131072 223201 2 [3,7] []))])),(16447,(Tree.step 16448 116574 2 [7,3,3,11,17,3,5,3,7,3] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem validated :
    validate floorMass ceilMass 11 [223,7] [223] 608 total = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
theorem reject {Y : Finset ℕ} (model : Model Y need target)
    (state : Known Y {223,7} {223}) (after : ∀p∈Y\{223,7},608≤p) : False := by
  have lb : floorMass≤need := by decide +kernel
  have ub : target≤ceilMass := by decide +kernel
  have outer : Model Y floorMass ceilMass :=
    ⟨model.rules,model.odd,lb.trans model.low,fun S hs => (model.high S hs).trans_le ub⟩
  apply sound outer 11 [223,7] [223] 608 total _ _ validated
  · simpa using state
  · simpa using after

end OMA.Weight257Check1280

/- The X source at index 1778 has no support in its allowed mass interval.
The 99 states below use the public Weight257Window certificate checker. -/
namespace OMA.Weight257Check1778
open Finset Weight257Window

def target : ℚ := (257:ℚ)^1778/2^((257^1778:ℕ).log2)
def need : ℚ := target*((2:ℚ)^64/(2^64+1))
private def floorMass : ℚ := 50015545087960212659367/50000000000000000000000
private def ceilMass : ℚ := 31259715679975132913799/31250000000000000000000


private def node13 : Tree := (Tree.step 2113568 44387100 3 [3,47,3,31,13,3,0,3,3,7,3,41,3,3,7,3,191,0,3,0,3,3,11,3,5,3,5,3,3,7,3,5,5,3,0,3,47,3,5,3] [(4226107,(Tree.step 4226108 69591315 3 [47,3,31,3,3,0,3,11,3,7,3,41,3,3,223,11,3,5,3,3,5,3,17,7,3,5,3,3,0,3,5,47,3,5,3,17,7,3,5,3] [(16777183,(Tree.step 16777184 81206580 3 [3,31,3,0,3,11,3,41,3,3,223,3,5,3,5,3,17,3,5,3,5,3,17,3,5,3,5,3] [(16842751,(Tree.step 16842752 104117265 3 [31,3,3,11,3,41,3,3,223,5,3,5,3,17,5,3,5,3,17,3,5,3,5,3,23,3] []))])),(16842751,(Tree.step 16842752 86750666 3 [31,3,3,11,3,41,3,3,223,5,3,5,3,17,5,3,3,5,5,3,17,3,5,3,23,3] []))])),(16777183,(Tree.step 16777184 48843074 3 [3,31,0,3,3,41,3,3,191,0,3,3,5,5,3,3,5,5,3,5] [(16842751,(Tree.step 16842752 58012724 3 [31,3,3,41,3,191,0,3,5,5,3,5,5,3,5,23] [(16904431,(Tree.step 16904432 65234392 3 [31,3,3,41,3,5,5,3,5,5,3,5,23,37] []))])),(16904431,(Tree.step 16904432 54247976 3 [31,3,3,41,3,5,5,3,5,5,3,5,37] []))])),(16842751,(Tree.step 16842752 52191164 3 [31,3,3,41,3,191,0,3,5,5,3,5,3,5,3,23] [(16904431,(Tree.step 16904432 57964055 3 [31,3,3,41,3,5,5,3,5,3,5,3,23,37] []))])),(16904431,(Tree.step 16904432 48806192 3 [31,3,3,41,3,5,5,3,5,3,5,3,37] []))])

private def node4 : Tree := (Tree.step 887724 23968544 3 [3,7,3,47,3,29,3,13,3,0,3,0,3,7,3,3,829,3,7,3,3,0,3,0,3,5,3,11,3,3,5,3,5,3,7,3,0,3,5,3,0] [(1048573,(Tree.step 5787031 156249849 3 [47,3,31,3,7,3,0,3,11,3,7,3,41,3,743,3,223,3,7,3,191,3,2749,3,0,3,31,3,11,3,5,3,7,3,5,3,17,3,59,7,3,5,3,13,3,7,3,5,3,13] [(16842751,(Tree.step 16842752 255670034 3 [31,3,7,3,11,3,3,41,3,743,3,223,3,191,3,2749,0,3,31,3,5,3,7,5,3,17,3,59,5,3,13,3,5,3,13,23,3,0] [(16904431,(Tree.step 18425922 534351755 3 [31,3,7,3,3,11,3,23,41,3,743,3,3,223,3,11,5,3,7,3,3,17,3,5,5,3,13,3,3,5,5,3,13,3,23,3,0,3,37,3,1489,3] [(134742007,(Tree.step 134742008 618999753 3 [3,233,3,23,3,743,3,7,3,11,3,3,5,3,5,3,3,5,3,5,3,3,5,3,1489,3,13,0,3] [(269484013,(Tree.step 269484014 672245826 3 [233,23,3,3,7,11,3,5,5,3,5,5,3,5,3,3,13,5] []))]))])),(134742007,(Tree.step 134742008 273569782 3 [3,3,23,743,3,3,11,3,3,89,3,3,5,59,3,3,3,5,3,0] [(269484013,(Tree.step 269484014 283493637 3 [23,3,11,89,5,3,5] []))]))])),(16904431,(Tree.step 16904432 237583855 3 [31,3,7,3,11,3,3,41,3,743,3,223,3,5,3,7,5,3,17,3,5,3,13,3,5,3,13,37,3,1489] []))])),(2113567,node13),(4226107,(Tree.step 4226108 30342118 3 [47,3,3,0,3,7,3,11,3,3,5,7,3,3,0,7,3] [(16777183,(Tree.step 16777184 32520425 3 [3,0,3,3,5,3,3] [(16842751,(Tree.step 16842752 37619599 3 [31,3,3,41,3,5,5,3,5,3,5,5,23] []))])),(16842751,(Tree.step 16842752 34919585 3 [31,3,3,41,3,5,5,3,5,3,3,5,23] []))])),(16777183,(Tree.step 16777184 25307635 3 [3,0,3,3,0,3,5,3] [(16842751,(Tree.step 16842752 28784146 3 [3,0,5] [(16904431,(Tree.step 16904432 30579654 3 [3,5] []))])),(16904431,(Tree.step 16904432 26793273 3 [3,5] []))])),(16842751,(Tree.step 16842752 27176363 3 [3,0,5] [(16904431,(Tree.step 16904432 28771333 3 [3,5] []))])),(16904431,(Tree.step 16904432 25296997 3 [3,5] []))])

private def node36 : Tree := (Tree.step 876201 23657425 3 [3,7,3,47,3,29,3,13,3,0,3,0,3,7,3,3,829,3,7,3,3,0,3,0,3,5,3,11,3,3,5,3,5,3,7,3,11,3,29,3,83] [(2113567,(Tree.step 2113568 43402953 3 [3,47,3,31,13,3,0,3,3,7,3,41,3,3,7,3,191,0,3,0,3,3,11,3,5,3,5,3,3,7,3,5,29,3,83,3,47,3,5,3] [(4226107,(Tree.step 4226108 67202278 3 [47,3,31,3,3,0,3,3,7,3,41,3,11,3,5,3,5,3,7,3,5,29,3,83,3,47,3,5,3,7,3,5] [(16842751,(Tree.step 16842752 83297442 3 [31,3,3,11,3,41,3,3,223,5,3,5,3,17,5,3,83,3,13,5,3,17,3,5,3,23,3] []))])),(16842751,(Tree.step 16842752 50921130 3 [31,3,3,41,3,191,0,3,5,5,3,5,83,3,5,3,23] [(16904431,(Tree.step 16904432 56401730 3 [31,3,3,41,3,5,5,3,5,83,3,5,3,23,37] []))])),(16904431,(Tree.step 16904432 47618952 3 [31,3,3,41,3,5,5,3,5,83,3,5,3,37] []))])),(4226107,(Tree.step 4226108 29845252 3 [47,3,3,0,3,7,3,11,3,3,5,7,3,29,3,83,7,3] [(16842751,(Tree.step 16842752 34307596 3 [31,3,3,41,3,5,5,3,5,83,3,3,5,23] []))])),(16842751,(Tree.step 16842752 26804247 3 [3,0,5,83] [(16904431,(Tree.step 16904432 28354592 3 [3,5,83] []))])),(16904431,(Tree.step 16904432 24950683 3 [3,5,83] []))])

private def node51 : Tree := (Tree.step 524288 4262807 2 [3,7,3,3,29,3,13,0,3,0,3,11,3,829,3,3,0,17,3,5,3,0,3,5] [(528391,(Tree.step 528392 7581252 2 [3,7,3,29,3,13,3,0,3,3,829,3,3,0,3,5,3,0,3,5,11,3,29] [(1048573,(Tree.step 1048574 11057031 2 [3,7,3,47,29,3,13,3,3,0,3,7,3,829,3,7,3,0,3,3,5,3,11,3,11,3,29,3,5,3,7] [(2113567,(Tree.step 2113568 15557024 2 [3,47,13,3,3,7,3,7,0,3,3,11,3,29,3,3,7,47,3] [(4226107,(Tree.step 4226108 21162216 3 [47,3,3,0,3,7,3,11,3,3,5,29,3,83,7,3,47,3,5,7,3] [(16842751,(Tree.step 16842752 23646176 3 [3,5,83,5,3] []))]))])),(4226107,(Tree.step 4226108 12476267 2 [47,3,3,7,11,3,29,3,7,7] []))])),(2113567,(Tree.step 2113568 9763081 2 [3,47,13,3,3,7,3,7,0,3,3,11,3,5,3,29,3,47,3] [(4226107,(Tree.step 4226108 10757117 2 [47,3,3,7,11,3,3,29,3,47,3,7] []))])),(4226107,(Tree.step 4226108 8222580 2 [3,29] []))])),(1048573,(Tree.step 1048574 5286135 2 [3,7,3,29,3,13,3,0,3,3,829,3,3,0,3,5,3,5,3] [(2113567,(Tree.step 2113568 6572321 2 [3,13,3,3,0,3,3,47] [(4226107,(Tree.step 4226108 7048942 2 [3,47] []))])),(4226107,(Tree.step 4226108 5620935 2 [3] []))])),(2113567,(Tree.step 2113568 5164826 2 [3,13,3,3,0,3,5,47] [(4226107,(Tree.step 4226108 5454663 2 [3,47] []))])),(4226107,(Tree.step 4226108 4477891 2 [3] []))])

private def node2 : Tree := (Tree.step 146334 2780350 2 [3,0,3,7,0,3,29,3,3,0,3,0,3,11,3,829,3,3,17,3,5] [(263167,(Tree.step 329617 6921956 2 [0,3,7,3,3,29,3,13,0,3,0,3,11,3,829,3,3,0,17,3,5,3,107,3,5,3] [(524287,node4),(528391,node36),(2113567,(Tree.step 2113568 8981947 2 [3,47,13,3,3,7,3,7,0,3,3,11,3,3,7,47,3] [(4226107,(Tree.step 4226108 9896441 2 [47,3,3,7,11,3,7,47,3,7] []))])),(4226107,(Tree.step 4226108 7507506 2 [3] []))])),(524287,node51),(528391,(Tree.step 528392 4250027 2 [3,7,3,29,3,13,3,0,3,3,829,3,3,0,3,5,3,11,3,29] [(2113567,(Tree.step 2113568 5147701 2 [3,13,3,3,0,3,29,47] [(4226107,(Tree.step 4226108 5435566 2 [3,29,47] []))])),(4226107,(Tree.step 4226108 4463790 2 [3,29] []))])),(2113567,(Tree.step 2113568 3301605 2 [] []))])

private def node73 : Tree := (Tree.step 32888 456671 2 [3,0,3,3,11,3,0,7,3,17,3,5] [(131071,(Tree.step 131072 641961 2 [3,0,3,0,3,7,3,0,3,5,3,11,3] [(263167,(Tree.step 263168 814047 2 [0,3,3,0,3,3,107] [(524287,(Tree.step 524288 962756 2 [3,0,3,107] [(528391,(Tree.step 528392 1136506 2 [3,29,3,59,13,3,0,11] [(1048573,(Tree.step 1048574 1188011 2 [3,29,3,59,3,11] []))]))])),(528391,(Tree.step 528392 962160 2 [] []))])),(524287,(Tree.step 524288 758410 2 [3,0,3] [(528391,(Tree.step 528392 891575 2 [] []))])),(528391,(Tree.step 528392 758004 2 [] []))])),(263167,(Tree.step 263168 568415 2 [0,3,3,0,3,107] [(524287,(Tree.step 524288 666264 2 [3,0,3,107] [(528391,(Tree.step 528392 776330 2 [] []))])),(528391,(Tree.step 528392 665951 2 [] []))]))])



private def total : Tree := (Tree.step 3217 35392 1 [3,0,3,7,0,3,0,3] [(4111,(Tree.step 14786 251363 2 [3,7,3,0,0,3,11,3,7,3,0,3,7] [(16447,node2),(32887,node73),(131071,(Tree.step 131072 316653 2 [3,3,0,7,3,7,3,11] [(263167,(Tree.step 263168 373645 2 [3] []))]))])),(8191,(Tree.step 8192 90061 2 [3,7,3,3,0,3,11,0,3,7] [(16381,(Tree.step 16382 133099 2 [3,7,3,0,0,3,11,3,7,181,3,7] [(16447,(Tree.step 16448 283878 2 [7,3,0,3,3,11,3,0,7,3,181,3,7,3,7,3,5,3] [(131071,(Tree.step 131072 354124 2 [3,3,0,7,3,3,5,3,11] [(263167,(Tree.step 263168 414402 2 [3] []))])),(263167,(Tree.step 263168 332643 2 [3] []))])),(131071,(Tree.step 131072 158206 2 [3,7] []))])),(16447,(Tree.step 16448 148472 2 [7,3,0,3,11,3,7,3,7,3,7,3,5] [(131071,(Tree.step 131072 174502 2 [3,7,5] []))]))])),(16447,(Tree.step 16448 51994 1 [7,3,7] []))])

set_option maxRecDepth 24000 in
set_option maxHeartbeats 18000000 in
private theorem validated :
    validate floorMass ceilMass 11 [] [] 608 total = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
theorem reject {Y : Finset ℕ} (model : Model Y need target)
    (state : Known Y (∅:Finset ℕ) (∅:Finset ℕ)) (after : ∀p∈Y\(∅:Finset ℕ),608≤p) : False := by
  have lb : floorMass≤need := by decide +kernel
  have ub : target≤ceilMass := by decide +kernel
  have outer : Model Y floorMass ceilMass :=
    ⟨model.rules,model.odd,lb.trans model.low,fun S hs => (model.high S hs).trans_le ub⟩
  apply sound outer 11 [] [] 608 total _ _ validated
  · simpa using state
  · simpa using after

end OMA.Weight257Check1778

/- Four raw H3 companion or dyadic balances are incompatible with their mass
intervals. The final theorem accepts both literal equations in the 607 branch. -/
namespace OMA.Weight257After1000
open Finset OMA.Weight257FiniteSource


/- The Y balance alone excludes the chosen record at 1075. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
theorem no1075 {e : ℕ} (je : 1075≤e) {P : Finset ℕ} (off : 607∉P)
    (pr : ∀p∈P,607≤p ∧ p.Prime ∧ ¬3∣p+1)
    (bal : (257^e+1)*2^(23-5)*(∏r∈P,(r+1))=
      2^(((257^1075:ℕ).log2)+1)*257^(e-1075)*(4196191/31)*(∏r∈P,r)) : False := by
  exact exclude (P:=P) (F:={607,223,19,7,5,3}) (O:={607,223}) (T:=257^e) (i:=((257^1075:ℕ).log2)+1) (k:=e-1075)
    (u:=(23-5)) (v:=(4196191/31)) (b:=1995) (g:=Weight257Check1075.target)
    (@Weight257Check1075.reject) pr off
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ((by decide : 2^64≤(257:ℕ)^8).trans (Nat.pow_le_pow_right (by decide) (show 8≤e by omega))) (odd_scale (d:=((257^1075:ℕ).log2)) je) (by decide +kernel) bal

/- The Y balance alone excludes the chosen record at 1201. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
theorem no1201 {e : ℕ} (je : 1201≤e) {P : Finset ℕ} (off : 607∉P)
    (pr : ∀p∈P,607≤p ∧ p.Prime ∧ ¬3∣p+1)
    (bal : (257^e+1)*2^(23-10)*(∏r∈P,(r+1))=
      2^(((257^1201:ℕ).log2)+1)*257^(e-1201)*(4196191/607)*(∏r∈P,r)) : False := by
  exact exclude (P:=P) (F:={223,31,7}) (O:={223,31}) (T:=257^e) (i:=((257^1201:ℕ).log2)+1) (k:=e-1201)
    (u:=(23-10)) (v:=(4196191/607)) (b:=7) (g:=Weight257Check1201.target)
    (@Weight257Check1201.reject) pr off
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ((by decide : 2^64≤(257:ℕ)^8).trans (Nat.pow_le_pow_right (by decide) (show 8≤e by omega))) (odd_scale (d:=((257^1201:ℕ).log2)) je) (by decide +kernel) bal

/- The X balance alone excludes the chosen record at 1280. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
theorem no1280 {a : ℕ} (ha : 64≤a) (da : ((257^1280:ℕ).log2)≤a) {P : Finset ℕ} (off : 607∉P)
    (pr : ∀p∈P,607≤p ∧ p.Prime ∧ ¬3∣p+1)
    (bal : (2^a+1)*2^8*(∏r∈P,(r+1))=
      2^(a-((257^1280:ℕ).log2))*257^(1280)*223*(∏r∈P,r)) : False := by
  exact exclude (P:=P) (F:={223,7}) (O:={223}) (T:=2^a) (i:=a-((257^1280:ℕ).log2)) (k:=1280)
    (u:=8) (v:=223) (b:=7) (g:=Weight257Check1280.target)
    (@Weight257Check1280.reject) pr off
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Nat.pow_le_pow_right (by decide) ha) (dyadic_scale (j:=1280) da) (by decide +kernel) bal

/- The X balance alone excludes the chosen record at 1778. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
theorem no1778 {a : ℕ} (ha : 64≤a) (da : ((257^1778:ℕ).log2)≤a) {P : Finset ℕ} (off : 607∉P)
    (pr : ∀p∈P,607≤p ∧ p.Prime ∧ ¬3∣p+1)
    (bal : (2^a+1)*2^0*(∏r∈P,(r+1))=
      2^(a-((257^1778:ℕ).log2))*257^(1778)*1*(∏r∈P,r)) : False := by
  exact exclude (P:=P) (F:=(∅:Finset ℕ)) (O:=(∅:Finset ℕ)) (T:=2^a) (i:=a-((257^1778:ℕ).log2)) (k:=1778)
    (u:=0) (v:=1) (b:=1) (g:=Weight257Check1778.target)
    (@Weight257Check1778.reject) pr off
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (Nat.pow_le_pow_right (by decide) ha) (dyadic_scale (j:=1778) da) (by decide +kernel) bal

/- Every one of the four quotient-band possibilities between 1001 and 2000
is incompatible with the original balance pair. -/
set_option maxRecDepth 24000 in
set_option maxHeartbeats 1000000 in
theorem exclude_four {j e a : ℕ} {w : ℕ×ℕ} {U V : Finset ℕ}
    (records : (j=1075 ∧ w=(5,31)) ∨ (j=1201 ∧ w=(10,607)) ∨
      (j=1280 ∧ w=(8,223)) ∨ (j=1778 ∧ w=(0,1)))
    (da : (257^j:ℕ).log2≤a) (ha : 64≤a) (je : j≤e) (no607 : 607∉U∪V)
    (prime : ∀p∈U∪V,607≤p ∧ p.Prime ∧ ¬3∣p+1 ∧ ¬5∣p+1 ∧ ¬7∣p+1)
    (left : (2^a+1)*2^w.1*(∏r∈U,(r+1))=
      2^(a-(257^j:ℕ).log2)*257^j*w.2*(∏r∈U,r))
    (right : (257^e+1)*2^(23-w.1)*(∏r∈V,(r+1))=
      2^((257^j:ℕ).log2+1)*257^(e-j)*(4196191/w.2)*(∏r∈V,r)) : False := by
  have xu (p : ℕ) (h : p∈U) : 607≤p ∧ p.Prime ∧ ¬3∣p+1 := by
    obtain ⟨big,pp,nt,_,_⟩ := prime p (mem_union_left _ h)
    exact ⟨big,pp,nt⟩
  have yv (p : ℕ) (h : p∈V) : 607≤p ∧ p.Prime ∧ ¬3∣p+1 := by
    obtain ⟨big,pp,nt,_,_⟩ := prime p (mem_union_right _ h)
    exact ⟨big,pp,nt⟩
  have x607 : 607∉U := fun h => no607 (mem_union_left _ h)
  have y607 : 607∉V := fun h => no607 (mem_union_right _ h)
  rcases records with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact no1075 je y607 yv right
  · exact no1201 je y607 yv right
  · exact no1280 ha da x607 xu left
  · exact no1778 ha da x607 xu left

end OMA.Weight257After1000

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R2_H3_R1_H4_R1.H1 := by
  intro j e a w U V lower da ha je _uv no607 _no991 pr wm binary companion
  have fit := OMA.Weight257.Allocations607.of_balances da je wm
    (fun p hp => (pr p (Finset.mem_union_left V hp)).2.1.pos)
    (fun p hp => (pr p (Finset.mem_union_right U hp)).2.1.pos) binary companion
  by_contra! small
  have band := OMA.Weight257.Allocations607.allocations2000
    (by omega : 1001≤j) small fit
  simp only [OMA.Weight257.Allocations607.choices2000, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq] at band
  exact OMA.Weight257After1000.exclude_four (by simpa only [Prod.mk.injEq] using band)
    da (by omega) je no607 pr binary companion
