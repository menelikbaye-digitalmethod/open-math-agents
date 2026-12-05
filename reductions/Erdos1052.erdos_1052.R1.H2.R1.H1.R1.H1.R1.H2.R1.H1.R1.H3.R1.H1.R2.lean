import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1

/-! This reduction classifies the odd multiplier of the two-adic exponent in
the eight-modulo-forty-eight branch. Each proper geometric factor beyond its
initial block has zero ternary cost. Distinct prime initial blocks cannot
both contain five, and a prime cube would force a composite Mersenne number.

The nine-prime normalization extends the six-prime balance of @studer.
The enclosing finite sieves and the two Lucas certificates come from the
reductions of @adammcarter and @b-ionut-r. The normalization, source graph,
and terminal product inequalities build on the canonical work of @Dugongue
and @adammcarter. The finite certificates below use exact rational arithmetic.
-/


namespace E11EightMod48

namespace E1052Strip

open scoped BigOperators

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- Prime divisors of the kernel and their successors force six fixed primes. -/
theorem forced_fixed {P : Finset ℕ}
    (step : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({3} : Finset ℕ) →
      ∀ p ∈ P, c ∣ p+1 → c ∈ P)
    (seed : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ ({3} : Finset ℕ) →
      c ∣ 1+3^11 → c ∈ P) :
    ({7,17,67,83,331,661} : Finset ℕ) ⊆ P := by
  have h67 := seed 67 (by norm_num) (by decide) (by decide) (by decide)
  have h661 := seed 661 (by norm_num) (by decide) (by decide) (by decide)
  have h331 := step 331 (by norm_num) (by decide) (by decide) 661 h661 (by decide)
  have h83 := step 83 (by norm_num) (by decide) (by decide) 331 h331 (by decide)
  have h7 := step 7 (by norm_num) (by decide) (by decide) 83 h83 (by decide)
  have h17 := step 17 (by norm_num) (by decide) (by decide) 67 h67 (by decide)
  simp [Finset.insert_subset_iff, h7, h17, h67, h83, h331, h661]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- Strip the arithmetic contribution of the six forced primes from the balance. -/
theorem strip_eleven {a : ℕ} {P : Finset ℕ}
    (hF : ({7,17,67,83,331,661} : Finset ℕ) ⊆ P)
    (hbal : (2^a+1)*(1+3^11)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*3^11*(∏ p ∈ P,p)) :
    (2^a+1)*8192*(∏ p ∈ P \ {7,17,67,83,331,661}, (p+1)) =
      2^(a+1)*6561*(∏ p ∈ P \ {7,17,67,83,331,661},p) := by
  rw [← Finset.prod_sdiff (f := fun p : ℕ => p+1) hF,
      ← Finset.prod_sdiff (f := fun p : ℕ => p) hF] at hbal
  have hnum : (∏ p ∈ ({7,17,67,83,331,661} : Finset ℕ), (p+1)) = 180778493952 := by decide
  have hden : (∏ p ∈ ({7,17,67,83,331,661} : Finset ℕ), p) = 144786913369 := by decide
  rw [hnum,hden] at hbal
  nlinarith only [hbal]

end E1052Strip

namespace E1052FiveLeaves

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- The Graham terminal-path bound on any closed component with unique
incoming ordinary factors. A terminal prime has no ordinary odd children. -/
theorem component_frontier {T : Finset ℕ} (β : ℕ → ℚ)
    (hT : ∀p∈T, p.Prime ∧ p≠2)
    (closed : ∀p∈T, ∀q, q.Prime → q≠2 → q≠3 → q∣p+1 → q∈T)
    (unique : ∀q∈T, ∀p∈T, ∀r∈T, q∣p+1 → q∣r+1 → p=r)
    (hb : ∀p∈T, 1+1/(p:ℚ)≤β p ∧ β p≤((p:ℚ)+1)/(p-1:ℚ))
    (step : ∀p∈T, ∀q∈T, q∣p+1 → β q≠((q:ℚ)+1)/(q-1:ℚ) →
      (1+1/(q:ℚ))*β p≤β q) :
    ∃L : Finset ℕ, L⊆T ∧
      (∀p∈L, ∀q, q.Prime → q≠2 → q∣p+1 → q=3) ∧
      (∏p∈T,(((p:ℚ)+1)/p))≤∏q∈L,β q := by
  classical
  obtain ⟨g,hg⟩ := exists_child ({3}:Finset ℕ)
  let L := T.filter (fun p => g p∉T)
  have subL : L⊆T := filter_subset _ _
  have gmem {p : ℕ} (hp : p∈T) (ng : g p≠1) : g p∈T := by
    obtain ⟨pr,n2,n3⟩ := (hg p).2.2.1 ng
    exact closed p hp (g p) pr n2 (by simpa using n3) (hg p).1
  have edges (p : ℕ) (hp : p∈T) (hm : g p∈T) : 2*(g p)≤p+1 :=
    two_mul_le (hT _ hm).1 (hT _ hm).2 (hT p hp).1 (hT p hp).2 (hg p).1
  refine ⟨L,subL,?_,?_⟩
  · intro p hp q pr n2 hd
    have ng := (mem_filter.mp hp).2
    have eq : g p=1 := by by_contra hn; exact ng (gmem (subL hp) hn)
    exact mem_singleton.mp ((hg p).2.1 eq q pr n2 hd)
  · have path : (∏p∈T,(1+1/(p:ℚ)))≤∏q∈L,β q := by
      apply path_bound g β T.card T rfl (fun p hp => (hT p hp).1.pos)
      · intro p hp gh
        have lo := (hT _ gh).1.two_le
        have lim := edges p hp gh
        omega
      · intro p hp r hr gh eq
        exact unique (g p) gh p hp r hr (hg p).1 (eq ▸ (hg r).1)
      · intro p hp
        exact (hb p hp).1
      · intro p hp gh
        by_cases eq : β (g p)=(((g p:ℕ):ℚ)+1)/((g p:ℕ)-1:ℚ)
        · rw [eq]
          exact (mul_le_mul_of_nonneg_left (hb p hp).2 (by positivity)).trans
            (B_step (hT _ gh).1.two_le (edges p hp gh))
        · exact step p hp (g p) gh (hg p).1 eq
    have ratios : (∏p∈T,(((p:ℚ)+1)/p))=∏p∈T,(1+1/(p:ℚ)) :=
      prod_congr rfl fun p hp => by
        have pn : (p:ℚ)≠0 := by exact_mod_cast (hT p hp).1.ne_zero
        rw [add_div,div_self pn]
    exact ratios.trans_le path

end E1052FiveLeaves


namespace E5RemainderLeaves

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (one_add_le_B B_step two_mul_le path_bound exists_child two_pow_of_no_odd_prime)


set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- Once the known nodes include every ternary donor, each remaining terminal
is Mersenne or has all of its odd successor factors in the known set. Two
different terminals use disjoint sets of these known nodes. -/
theorem remainder_bound {Q K : Finset ℕ} (sub : K⊆Q)
    (valid : ∀ p∈Q,p.Prime ∧ p≠2 ∧ p≠3)
    (paid : ∀ p∈Q,3∣p+1 → p∈K)
    (closed : ∀ p∈Q,∀ q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q)
    (unique : ∀ q∈Q,∀ p∈Q,∀ x∈Q,q∣p+1 → q∣x+1 → p=x) :
    ∃ H M : Finset ℕ, H⊆Q\K ∧ M⊆Q\K ∧
      (∀ p∈H,(∃ q∈K,q∣p+1) ∧ ∀ q,q.Prime → q≠2 → q∣p+1 → q∈K) ∧
      (∀ p∈M,∃ e : ℕ,p+1=2^e) ∧
      (∀ p∈H,∀ r∈H,∀ q∈K,q∣p+1 → q∣r+1 → p=r) ∧
      (∀ p∈H,∀ q∈K,q∣p+1 → ∀ r∈K,¬q∣r+1) ∧
      (fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) Q ≤ (fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) K*((∏p∈H,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p)*(∏p∈M,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p)) := by
  classical
  let R := Q\K
  let N := insert 3 K
  obtain ⟨g,hg⟩ := exists_child N
  let L := R.filter (fun p => g p∉R)
  let F := fun p : ℕ => ∃ q∈K,q∣p+1
  let H := L.filter F
  let M := L.filter (fun p => ¬F p)
  have hL : L⊆R := filter_subset _ _
  have hH : H⊆R := (filter_subset _ _).trans hL
  have hM : M⊆R := (filter_subset _ _).trans hL
  have rQ : R⊆Q := sdiff_subset
  have path : (∏p∈R,(1+1/(p:ℚ)))≤∏p∈L,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p := by
    apply path_bound g (fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) R.card R rfl
    · intro p hp; exact (valid p (rQ hp)).1.pos
    · intro p hp hc
      have hh := two_mul_le (valid _ (rQ hc)).1 (valid _ (rQ hc)).2.1
        (valid p (rQ hp)).1 (valid p (rQ hp)).2.1 (hg p).1
      have := (valid _ (rQ hc)).1.two_le
      omega
    · intro p hp x hx hc eq
      exact unique _ (rQ hc) p (rQ hp) x (rQ hx) (hg p).1 (eq ▸ (hg x).1)
    · intro p hp; exact one_add_le_B (valid p (rQ hp)).1.two_le
    · intro p hp hc
      exact B_step (valid _ (rQ hc)).1.two_le (two_mul_le (valid _ (rQ hc)).1 (valid _ (rQ hc)).2.1
        (valid p (rQ hp)).1 (valid p (rQ hp)).2.1 (hg p).1)
  have support (p : ℕ) (hp : p∈L) (q : ℕ) (pr : q.Prime) (q2 : q≠2) (hd : q∣p+1) : q∈K := by
    obtain ⟨hpR, hout⟩ := mem_filter.mp hp
    have he : g p=1 := by
      by_contra hn
      obtain ⟨gp,g2,gn⟩ := (hg p).2.2.1 hn
      have sep : g p≠3 ∧ g p∉K := by simpa [N] using gn
      exact hout (mem_sdiff.mpr ⟨closed p (rQ hpR) _ gp g2 sep.1 (hg p).1,sep.2⟩)
    have either : q=3 ∨ q∈K := by simpa [N] using (hg p).2.1 he q pr q2 hd
    rcases either with rfl|hk
    · exact False.elim ((mem_sdiff.mp hpR).2 (paid p (rQ hpR) hd))
    · exact hk
  have hr (p : ℕ) (hp : p∈M) : ∃ e : ℕ,p+1=2^e := by
    obtain ⟨pl,no⟩:=mem_filter.mp hp
    apply two_pow_of_no_odd_prime
    intro c pr c2 d
    exact no ⟨c,support p pl c pr c2 d,d⟩
  refine ⟨H,M,hH,hM,?_,hr,?_,?_,?_⟩
  · intro p hp
    exact ⟨(mem_filter.mp hp).2,support p (mem_filter.mp hp).1⟩
  · intro p hp r hr q hq
    exact unique q (sub hq) p (rQ (hH hp)) r (rQ (hH hr))
  · intro p hp q hq hd r hkr d
    have eq := unique q (sub hq) p (rQ (hH hp)) r (sub hkr) hd d
    exact (mem_sdiff.mp (hH hp)).2 (eq ▸ hkr)
  · have ident : (fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) R=∏p∈R,(1+1/(p:ℚ)) := by
      apply prod_congr rfl
      intro p hp
      have nz : (p:ℚ)≠0 := by exact_mod_cast (valid p (rQ hp)).1.ne_zero
      field_simp
    have split : (∏p∈H,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p)*(∏p∈M,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p)=∏p∈L,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p := prod_filter_mul_prod_filter_not _ _ _
    have mult : (fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) R*(fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) K=(fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) Q := prod_sdiff sub
    rw [←mult,mul_comm ((fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) R),split,ident]
    exact mul_le_mul_of_nonneg_left path (prod_nonneg fun p hp => by positivity)

end E5RemainderLeaves

namespace E5RemainderLeaves
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (tail_bound)


set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem small_mersenne {p e : ℕ} (h : p.Prime) (eq : p+1=2^e)
    (small : p<2^29-1) : p∈({3,7,31,127,8191,131071,524287}:Finset ℕ) := by
  have bound : e≤28 := by
    by_contra! large
    have w : (2:ℕ)^29≤2^e := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have pform : p=2^e-1 := by omega
  rw [pform] at h ⊢
  interval_cases e <;> first | decide +kernel | norm_num at h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem cap_anti {p q : ℕ} (hp : 2≤p) (h : p≤q) : (fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) q≤(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p := by
  have a : (2:ℚ)≤p := by exact_mod_cast hp
  have b : (p:ℚ)≤q := by exact_mod_cast h
  apply (div_le_div_iff₀ (by linarith : 0<(q:ℚ)-1) (by linarith : 0<(p:ℚ)-1)).2
  nlinarith

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem one_cap {p : ℕ} (h : 2≤p) : 1≤(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p := by
  have a : (2:ℚ)≤p := by exact_mod_cast h
  apply (one_le_div (by linarith : 0<(p:ℚ)-1)).2
  linarith

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem base_product {Q K : Finset ℕ} (sub : K⊆Q) (valid : ∀p∈Q,0<p)
    {p : ℕ} (mem : p∈Q) (outside : p∉K) :
    (fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) K*(((p:ℚ)+1)/p) ≤ (fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) Q := by
  have inclusion : insert p K⊆Q := insert_subset_iff.mpr ⟨mem,sub⟩
  have good (q : ℕ) (hq : q∈Q) : 1≤((q:ℚ)+1)/q := by
    apply (one_le_div (show (0:ℚ)<q by exact_mod_cast valid q hq)).2
    linarith
  have h := prod_le_prod_of_subset_of_one_le (f:=fun q:ℕ => ((q:ℚ)+1)/q) inclusion
    (fun _ hm => zero_le_one.trans (good _ (inclusion hm))) (fun _ hm _ => good _ hm)
  rw [prod_insert outside, mul_comm] at h
  exact h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem powers_form {p : ℕ} (pr : p.Prime) (ne : p≠2)
    (simplicity : ∀ q, q.Prime → q≠2 → q∣p+1 → ¬q^2∣p+1) :
    let W := (p+1).primeFactors.erase 2
    p+1=2^(p+1).factorization 2*(∏ q∈W,q) := by
  have pos : p+1≠0 := by omega
  have even : 2∣p+1 := by rcases pr.eq_two_or_odd with bad|good; exact False.elim (ne bad); omega
  have htwo := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,even,pos⟩
  have all := Nat.prod_factorization_pow_eq_self pos
  rw [Finsupp.prod,Nat.support_factorization] at all
  have exp (q : ℕ) (hq : q∈(p+1).primeFactors.erase 2) : (p+1).factorization q=1 := by
    obtain ⟨h2, hf⟩ := mem_erase.mp hq
    have qp := Nat.prime_of_mem_primeFactors hf
    have d := Nat.dvd_of_mem_primeFactors hf
    have x := qp.factorization_pos_of_dvd pos d
    have y : ¬2≤(p+1).factorization q := fun high => simplicity q qp h2 d ((qp.pow_dvd_iff_le_factorization pos).2 high)
    omega
  have rem : (∏q∈(p+1).primeFactors.erase 2,q^(p+1).factorization q)=∏q∈(p+1).primeFactors.erase 2,q := by
    apply prod_congr rfl
    intro q hq
    rw [exp q hq,pow_one]
  have factor := mul_prod_erase (p+1).primeFactors (fun q:ℕ => q^(p+1).factorization q) htwo
  rw [all,rem] at factor
  exact factor.symm

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- Finite checks over subsets of the available parent labels and binary
exponents at most 31 certify a numerical bound for a fixed known set. -/
theorem finite_upper {Q K D J : Finset ℕ} {hi : ℚ} (f : ℕ → ℕ)
    (sub : K⊆Q) (ban : Disjoint Q D)
    (valid : ∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3)
    (paid : ∀p∈Q,3∣p+1 → p∈K)
    (closed : ∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q)
    (unique : ∀q∈Q,∀p∈Q,∀x∈Q,q∣p+1 → q∣x+1 → p=x)
    (square : ∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1)
    (high : (fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) Q≤hi) (Jpos : ∀p∈J,2≤p)
    (sizes : ∀k∈(fun K : Finset ℕ => K.filter (fun q => ∀p∈K,¬q∣p+1)) K,2≤f k ∧ f k≤2^30)
    (mers : ∀p∈({3,7,31,127,8191,131071,524287}:Finset ℕ),p∈K ∨ p∈D ∨ p∈J ∨ hi<(fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) K*(((p:ℚ)+1)/p))
    (cert : ∀W∈((fun K : Finset ℕ => K.filter (fun q => ∀p∈K,¬q∣p+1)) K).powerset, ∀ wn : W.Nonempty, ∀e : Fin 32,
      let p := 2^e.val*(∏q∈W,q)-1
      f (W.min' wn)≤p ∨ p∈K ∨ p∈D ∨ hi<(fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) K*(((p:ℚ)+1)/p) ∨
        p%3≠1 ∨ ¬p.Prime) :
    (fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) Q ≤ (fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) K*((∏q∈(fun K : Finset ℕ => K.filter (fun q => ∀p∈K,¬q∣p+1)) K,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) (f q))*((∏p∈J,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p)*(536870912/536870908))) := by
  classical
  obtain ⟨H,M,subH,subM,support,mp,uniq,unused,estimate⟩ := remainder_bound sub valid paid closed unique
  have vpos (p : ℕ) (hp : p∈Q) := (valid p hp).1.pos
  have ok (p : ℕ) (hp : p∈Q\K) : p∉K ∧ p∉D ∧ (fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) K*(((p:ℚ)+1)/p)≤hi := by
    obtain ⟨hq,hk⟩ := mem_sdiff.mp hp
    exact ⟨hk,fun h => disjoint_left.mp ban hq h,(base_product sub vpos hq hk).trans high⟩
  have lempr (p : ℕ) (hp : p∈H) : p.Prime := (valid p (mem_sdiff.mp (subH hp)).1).1
  have resp (p : ℕ) (hp : p∈H) :
      ∃q∈(fun K : Finset ℕ => K.filter (fun q => ∀p∈K,¬q∣p+1)) K,q∣p+1 ∧ f q≤p := by
    obtain ⟨q,hq,qd⟩ := (support p hp).1
    have r := subH hp
    have pq := (mem_sdiff.mp r).1
    have pk := (mem_sdiff.mp r).2
    have vu:=valid p pq
    let W := (p+1).primeFactors.erase 2
    have wmem : q∈W := mem_erase.mpr ⟨(valid q (sub hq)).2.1,
      Nat.mem_primeFactors.mpr ⟨(valid q (sub hq)).1,qd,by omega⟩⟩
    have wn : W.Nonempty := ⟨q,wmem⟩
    have subW : W⊆(fun K : Finset ℕ => K.filter (fun q => ∀p∈K,¬q∣p+1)) K := by
      intro x hx
      obtain ⟨hne,hf⟩:=mem_erase.mp hx
      have d:=Nat.dvd_of_mem_primeFactors hf
      have hk: x∈K := (support p hp).2 x (Nat.prime_of_mem_primeFactors hf) hne d
      exact mem_filter.mpr ⟨hk,unused p hp x hk d⟩
    have form := powers_form vu.1 vu.2.1 (fun u pu u2 ud => by
      by_cases h3:u=3
      · subst u; exact False.elim (pk (paid p pq ud))
      · exact square p pq u pu u2 h3 ud)
    change p+1=2^(p+1).factorization 2*(∏q∈W,q) at form
    have mk := W.min'_mem wn
    have fr := sizes _ (subW mk)
    refine ⟨_,subW mk,Nat.dvd_of_mem_primeFactors (mem_of_mem_erase mk),?_⟩
    by_contra! lt
    have prodPositive : 0<∏q∈W,q := prod_pos (fun q hq => (Nat.prime_of_mem_primeFactors (mem_of_mem_erase hq)).pos)
    have bpow := Nat.mul_le_mul_left (2^(p+1).factorization 2) (show 1≤∏q∈W,q by omega)
    simp only [Nat.mul_one] at bpow
    have ep : (p+1).factorization 2<32 := by
      by_contra! hh
      have z := Nat.pow_le_pow_right (by decide : (0:ℕ)<2) hh
      omega
    have res := cert W (mem_powerset.mpr subW) wn ⟨_,ep⟩
    change f (W.min' wn)≤2^(p+1).factorization 2*(∏q∈W,q)-1 ∨ _ at res
    have eq : 2^(p+1).factorization 2*(∏q∈W,q)-1=p := by omega
    simp only [eq] at res
    have rem := ok p r
    have nzero : p%3≠0 := by
      intro h
      exact vu.2.2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three vu.1).mp (Nat.dvd_of_mod_eq_zero h)).symm
    have no3 : ¬3∣p+1 := fun h => pk (paid p pq h)
    have residue : p%3=1 := by omega
    rcases res with v|v|v|v|v|v
    · omega
    · exact rem.1 v
    · exact rem.2.1 v
    · exact (not_lt_of_ge rem.2.2) v
    · exact v residue
    · exact v vu.1
  choose! g gr gd ge using resp
  have inj : Set.InjOn g ↑H := by
    intro x hx y hy eq
    exact uniq x hx y hy (g x) (mem_filter.mp (gr x hx)).1 (gd x hx) (eq ▸ gd y hy)
  have im : H.image g⊆(fun K : Finset ℕ => K.filter (fun q => ∀p∈K,¬q∣p+1)) K := by
    intro x hx
    obtain ⟨p,hp,rfl⟩:=mem_image.mp hx
    exact gr p hp
  have hpBound : (∏p∈H,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p)≤∏q∈(fun K : Finset ℕ => K.filter (fun q => ∀p∈K,¬q∣p+1)) K,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) (f q) := by
    calc _ ≤ ∏p∈H,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) (f (g p)) := prod_le_prod
          (fun p hp => zero_le_one.trans (one_cap (lempr p hp).two_le))
          (fun p hp => cap_anti (sizes _ (gr p hp)).1 (ge p hp))
      _ = ∏x∈H.image g,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) (f x) := (prod_image (f:=fun x : ℕ => (fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) (f x)) inj).symm
      _ ≤ _ := prod_le_prod_of_subset_of_one_le im
         (fun _ hx => zero_le_one.trans (one_cap (sizes _ (im hx)).1)) (fun _ hx _ => one_cap (sizes _ hx).1)
  let U := M.filter (fun p => p<2^29-1)
  let V := M.filter (fun p => ¬p<2^29-1)
  have sm : U⊆J := by
    intro p hp
    obtain ⟨hm,lt⟩:=mem_filter.mp hp
    obtain ⟨e,eq⟩:=mp p hm
    have h:=mers p (small_mersenne (valid p (mem_sdiff.mp (subM hm)).1).1 eq lt)
    have rest:=ok p (subM hm)
    exact ((h.resolve_left rest.1).resolve_left rest.2.1).resolve_right (not_lt_of_ge rest.2.2)
  have hU := prod_le_prod_of_subset_of_one_le (f:=(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1))) sm
    (fun _ hx => zero_le_one.trans (one_cap (Jpos _ (sm hx)))) (fun _ hx _ => one_cap (Jpos _ hx))
  have hV := tail_bound V.card V (2^29-1) rfl (by decide)
    (fun p hp => by have := (mem_filter.mp hp).2; omega)
    (fun p hp q hq lt => by
      obtain ⟨e,he⟩:=mp p (mem_filter.mp hp).1
      obtain ⟨d,hd⟩:=mp q (mem_filter.mp hq).1
      have ed : e<d := by
        by_contra! h
        have pr := Nat.pow_le_pow_right (by decide : (0:ℕ)<2) h
        omega
      have fit := Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (show e+1≤d by omega)
      rw [pow_succ] at fit
      omega)
  have tiny : (∏p∈V,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p)≤(536870912/536870908:ℚ) := by
    exact hV.trans (by norm_num)
  have msplit : (∏p∈U,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p)*(∏p∈V,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p)=∏p∈M,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p := prod_filter_mul_prod_filter_not _ _ _
  have mpos : 0≤∏p∈V,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p := prod_nonneg (fun p hp => zero_le_one.trans
    (one_cap (valid p (mem_sdiff.mp (subM (mem_filter.mp hp).1)).1).1.two_le))
  have jp : 0≤∏p∈J,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p := prod_nonneg (fun p hp => zero_le_one.trans (one_cap (Jpos p hp)))
  have mB := mul_le_mul hU tiny mpos jp
  rw [msplit] at mB
  have zeroM : 0≤∏p∈M,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p := prod_nonneg (fun p hp => zero_le_one.trans
    (one_cap (valid p (mem_sdiff.mp (subM hp)).1).1.two_le))
  have zeroRoots : 0≤∏p∈(fun K : Finset ℕ => K.filter (fun q => ∀p∈K,¬q∣p+1)) K,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) (f p) := prod_nonneg (fun p hp => zero_le_one.trans (one_cap (sizes p hp).1))
  exact estimate.trans (mul_le_mul_of_nonneg_left (mul_le_mul hpBound mB zeroM zeroRoots)
    (prod_nonneg fun p hp => by positivity))

end E5RemainderLeaves


namespace E5RemainderLeaves
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (one_add_le_B B_step two_mul_le path_bound exists_child two_pow_of_no_odd_prime tail_bound)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem multi_remainder {Q K : Finset ℕ} (sub : K⊆Q)
    (valid : ∀ p∈Q,p.Prime ∧ p≠2 ∧ p≠3)
    (closed : ∀ p∈Q,∀ q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q)
    (unique : ∀ q∈Q,∀ p∈Q,∀ x∈Q,q∣p+1 → q∣x+1 → p=x) :
    ∃ H M : Finset ℕ, H⊆Q\K ∧ M⊆Q\K ∧
      (∀ p∈H,(∃ q∈insert 3 K,q∣p+1) ∧ ∀ q,q.Prime → q≠2 → q∣p+1 → q∈insert 3 K) ∧
      (∀ p∈M,∃ e : ℕ,p+1=2^e) ∧
      (∀ p∈H,∀ r∈H,∀ q∈K,q∣p+1 → q∣r+1 → p=r) ∧
      (∀ p∈H,∀ q∈K,q∣p+1 → ∀ r∈K,¬q∣r+1) ∧
      (fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) Q ≤ (fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) K*((∏p∈H,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p)*(∏p∈M,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p)) := by
  classical
  let R := Q\K
  let N := insert 3 K
  obtain ⟨g,hg⟩ := exists_child N
  let L := R.filter (fun p => g p∉R)
  let F := fun p : ℕ => ∃ q∈insert 3 K,q∣p+1
  let H := L.filter F
  let M := L.filter (fun p => ¬F p)
  have hL : L⊆R := filter_subset _ _
  have hH : H⊆R := (filter_subset _ _).trans hL
  have hM : M⊆R := (filter_subset _ _).trans hL
  have rQ : R⊆Q := sdiff_subset
  have path : (∏p∈R,(1+1/(p:ℚ)))≤∏p∈L,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p := by
    apply path_bound g (fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) R.card R rfl
    · intro p hp; exact (valid p (rQ hp)).1.pos
    · intro p hp hc
      have hh := two_mul_le (valid _ (rQ hc)).1 (valid _ (rQ hc)).2.1
        (valid p (rQ hp)).1 (valid p (rQ hp)).2.1 (hg p).1
      have := (valid _ (rQ hc)).1.two_le
      omega
    · intro p hp x hx hc eq
      exact unique _ (rQ hc) p (rQ hp) x (rQ hx) (hg p).1 (eq ▸ (hg x).1)
    · intro p hp; exact one_add_le_B (valid p (rQ hp)).1.two_le
    · intro p hp hc
      exact B_step (valid _ (rQ hc)).1.two_le (two_mul_le (valid _ (rQ hc)).1 (valid _ (rQ hc)).2.1
        (valid p (rQ hp)).1 (valid p (rQ hp)).2.1 (hg p).1)
  have support (p : ℕ) (hp : p∈L) (q : ℕ) (pr : q.Prime) (q2 : q≠2) (hd : q∣p+1) : q∈insert 3 K := by
    obtain ⟨hpR, hout⟩ := mem_filter.mp hp
    have he : g p=1 := by
      by_contra hn
      obtain ⟨gp,g2,gn⟩ := (hg p).2.2.1 hn
      have sep : g p≠3 ∧ g p∉K := by simpa [N] using gn
      exact hout (mem_sdiff.mpr ⟨closed p (rQ hpR) _ gp g2 sep.1 (hg p).1,sep.2⟩)
    exact (hg p).2.1 he q pr q2 hd
  have hr (p : ℕ) (hp : p∈M) : ∃ e : ℕ,p+1=2^e := by
    obtain ⟨pl,no⟩:=mem_filter.mp hp
    apply two_pow_of_no_odd_prime
    intro c pr c2 d
    exact no ⟨c,support p pl c pr c2 d,d⟩
  refine ⟨H,M,hH,hM,?_,hr,?_,?_,?_⟩
  · intro p hp
    exact ⟨(mem_filter.mp hp).2,support p (mem_filter.mp hp).1⟩
  · intro p hp r hr q hq dp dr
    exact unique q (sub hq) p (rQ (hH hp)) r (rQ (hH hr)) dp dr
  · intro p hp q hq hd r hkr d
    have eq := unique q (sub hq) p (rQ (hH hp)) r (sub hkr) hd d
    exact (mem_sdiff.mp (hH hp)).2 (eq ▸ hkr)
  · have ident : (fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) R=∏p∈R,(1+1/(p:ℚ)) := by
      apply prod_congr rfl
      intro p hp
      have nz : (p:ℚ)≠0 := by exact_mod_cast (valid p (rQ hp)).1.ne_zero
      field_simp
    have split : (∏p∈H,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p)*(∏p∈M,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p)=∏p∈L,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p := prod_filter_mul_prod_filter_not _ _ _
    have mult : (fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) R*(fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) K=(fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) Q := prod_sdiff sub
    rw [←mult,mul_comm ((fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) R),split,ident]
    exact mul_le_mul_of_nonneg_left path (prod_nonneg fun p hp => by positivity)


set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem multi_powers {p : ℕ} (pr : p.Prime) (ne : p≠2)
    (simplicity : ∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) :
    let W := ((p+1).primeFactors.erase 2).erase 3
    p+1=2^(p+1).factorization 2*3^(p+1).factorization 3*(∏q∈W,q) := by
  classical
  have pos : p+1≠0 := by omega
  have even : 2∣p+1 := by rcases pr.eq_two_or_odd with h|h; exact False.elim (ne h); omega
  let S := (p+1).primeFactors.erase 2
  let W := S.erase 3
  let f (q : ℕ) := q^(p+1).factorization q
  have h2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,even,pos⟩
  have all := Nat.prod_factorization_pow_eq_self pos
  rw [Finsupp.prod,Nat.support_factorization] at all
  have two := mul_prod_erase (p+1).primeFactors f h2
  change f 2*(∏q∈S,f q)=∏q∈(p+1).primeFactors,q^(p+1).factorization q at two
  rw [all] at two
  have three : f 3*(∏q∈W,f q)=∏q∈S,f q := by
    by_cases h3 : 3∈S
    · exact mul_prod_erase S f h3
    · have z : (p+1).factorization 3=0 := Nat.factorization_eq_zero_of_not_dvd (fun d =>
        h3 (mem_erase.mpr ⟨by decide,Nat.mem_primeFactors.mpr ⟨Nat.prime_three,d,pos⟩⟩))
      simp [f,W,erase_eq_of_notMem h3,z]
  have ww : (∏q∈W,f q)=∏q∈W,q := by
    apply prod_congr rfl
    intro q hq
    obtain ⟨q3,hS⟩ := mem_erase.mp hq
    obtain ⟨q2,hf⟩ := mem_erase.mp hS
    have qp := Nat.prime_of_mem_primeFactors hf
    have d := Nat.dvd_of_mem_primeFactors hf
    have lo := qp.factorization_pos_of_dvd pos d
    have hi : ¬2≤(p+1).factorization q := fun h => simplicity q qp q2 q3 d ((qp.pow_dvd_iff_le_factorization pos).2 h)
    have eq : (p+1).factorization q=1 := by omega
    simp [f,eq]
  rw [←three,ww] at two
  change p+1=f 2*f 3*(∏q∈W,q)
  simpa [mul_assoc] using two.symm

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem multi_upper {Q K D J : Finset ℕ} {hi : ℚ} {t g : ℕ} (f : ℕ→ℕ)
    (sub : K⊆Q) (ban : Disjoint Q D)
    (valid : ∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3)
    (budget : (∑p∈Q\K,(p+1).factorization 3)≤t)
    (closed : ∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q)
    (unique : ∀q∈Q,∀p∈Q,∀x∈Q,q∣p+1 → q∣x+1 → p=x)
    (square : ∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1)
    (high : (fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) Q≤hi) (Jpos : ∀p∈J,2≤p)
    (sizes : ∀k∈(fun K : Finset ℕ => K.filter (fun q => ∀p∈K,¬q∣p+1)) K,2≤f k ∧ f k≤2^30) (gsize : 2≤g ∧ g≤2^30)
    (mers : ∀p∈({3,7,31,127,8191,131071,524287}:Finset ℕ),p∈K ∨ p∈D ∨ p∈J ∨ hi<(fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) K*(((p:ℚ)+1)/p))
    (cert : ∀W∈((fun K : Finset ℕ => K.filter (fun q => ∀p∈K,¬q∣p+1)) K).powerset,∀c : Fin (t+1),∀e : Fin 32,
      let p:=2^e.val*3^c.val*(∏q∈W,q)-1
      (if wn : W.Nonempty then f (W.min' wn) else g)≤p ∨ (W=∅ ∧ c.val=0) ∨
      p∈K ∨ p∈D ∨ hi<(fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) K*(((p:ℚ)+1)/p) ∨ ¬p.Prime) :
    (fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) Q≤(fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) K*(((∏q∈(fun K : Finset ℕ => K.filter (fun q => ∀p∈K,¬q∣p+1)) K,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) (f q))*(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) g^t)*
      ((∏p∈J,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p)*(536870912/536870908))) := by
  classical
  obtain ⟨H,M,subH,subM,support,mp,uniq,unused,estimate⟩ := multi_remainder sub valid closed unique
  have vpos (p : ℕ) (hp : p∈Q) := (valid p hp).1.pos
  have ok (p : ℕ) (hp : p∈Q\K) : p∉K ∧ p∉D ∧ (fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) K*(((p:ℚ)+1)/p)≤hi := by
    obtain ⟨hq,hk⟩ := mem_sdiff.mp hp
    exact ⟨hk,fun h => disjoint_left.mp ban hq h,(base_product sub vpos hq hk).trans high⟩
  have lempr (p : ℕ) (hp : p∈H) : p.Prime := (valid p (mem_sdiff.mp (subH hp)).1).1
  let W (p : ℕ) := ((p+1).primeFactors.erase 2).erase 3
  let v (p : ℕ) := (p+1).factorization 3
  have ws (p : ℕ) (hp : p∈H) : W p⊆(fun K : Finset ℕ => K.filter (fun q => ∀p∈K,¬q∣p+1)) K := by
    intro q hq
    obtain ⟨q3,h2⟩ := mem_erase.mp hq
    obtain ⟨q2,hf⟩ := mem_erase.mp h2
    have d := Nat.dvd_of_mem_primeFactors hf
    have hk := (mem_insert.mp ((support p hp).2 q (Nat.prime_of_mem_primeFactors hf) q2 d)).resolve_left q3
    exact mem_filter.mpr ⟨hk,unused p hp q hk d⟩
  have mixed (p : ℕ) (hp : p∈H) : (W p).Nonempty ∨ 0<v p := by
    obtain ⟨q,hq,div⟩ := (support p hp).1
    rcases mem_insert.mp hq with rfl|hk
    · exact Or.inr (Nat.prime_three.factorization_pos_of_dvd (by omega : p+1≠0) div)
    · have e := valid q (sub hk)
      exact Or.inl ⟨q,mem_erase.mpr ⟨e.2.2,mem_erase.mpr ⟨e.2.1,Nat.mem_primeFactors.mpr ⟨e.1,div,by omega⟩⟩⟩⟩
  have minimum (p : ℕ) (hp : p∈H) :
      (if wn : (W p).Nonempty then f ((W p).min' wn) else g)≤p := by
    let b := if wn : (W p).Nonempty then f ((W p).min' wn) else g
    have bs : b≤2^30 := by
      dsimp only [b]; split
      next wn => exact (sizes _ (ws p hp ((W p).min'_mem wn))).2
      next => exact gsize.2
    have rem := subH hp
    have pq := (mem_sdiff.mp rem).1
    have vp := valid p pq
    have cv : v p≤t := (single_le_sum (f:=v) (fun x _ => Nat.zero_le _) rem).trans budget
    have form := multi_powers vp.1 vp.2.1 (square p pq)
    change p+1=2^(p+1).factorization 2*3^(v p)*(∏q∈W p,q) at form
    have posW : 0<∏q∈W p,q := prod_pos (fun q hq =>
      (Nat.prime_of_mem_primeFactors (mem_of_mem_erase (mem_of_mem_erase hq))).pos)
    have hpower : 2^(p+1).factorization 2≤p+1 := by
      calc _ ≤ 2^(p+1).factorization 2*3^(v p) := Nat.le_mul_of_pos_right _ (by positivity : (0:ℕ)<3^(v p))
           _ ≤ 2^(p+1).factorization 2*3^(v p)*(∏q∈W p,q) := Nat.le_mul_of_pos_right _ posW
           _ = _ := form.symm
    change b≤p
    by_contra! small
    have eBound : (p+1).factorization 2<32 := by
      by_contra! hh
      have h := Nat.pow_le_pow_right (by decide : (0:ℕ)<2) hh
      omega
    have h := cert (W p) (mem_powerset.mpr (ws p hp)) ⟨v p,by omega⟩ ⟨_,eBound⟩
    change b≤2^(p+1).factorization 2*3^(v p)*(∏q∈W p,q)-1 ∨ _ at h
    have eq : 2^(p+1).factorization 2*3^(v p)*(∏q∈W p,q)-1=p := by omega
    simp only [eq] at h
    rcases h with z|z|z|z|z|z
    · omega
    · have non := mixed p hp
      obtain ⟨noW,zero⟩ := z
      change v p=0 at zero
      exact non.elim (fun w => w.ne_empty noW) (fun vv => by omega)
    · exact (ok p rem).1 z
    · exact (ok p rem).2.1 z
    · exact (not_lt_of_ge (ok p rem).2.2) z
    · exact z vp.1
  let O := H.filter (fun p => (W p).Nonempty)
  let Vt := H.filter (fun p => ¬(W p).Nonempty)
  have sO : O⊆H := filter_subset _ _
  have sT : Vt⊆H := filter_subset _ _
  have rg (p : ℕ) (hp : p∈O) :
      ∃q∈(fun K : Finset ℕ => K.filter (fun q => ∀p∈K,¬q∣p+1)) K,q∣p+1 ∧ f q≤p := by
    have wn := (mem_filter.mp hp).2
    have mem := (W p).min'_mem wn
    have lim := minimum p (sO hp)
    rw [dif_pos wn] at lim
    exact ⟨_,ws p (sO hp) mem,Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_of_mem_erase mem)),lim⟩
  choose! code lab dvd thresh using rg
  have inj : Set.InjOn code ↑O := by
    intro x hx y hy eq
    exact uniq x (sO hx) y (sO hy) (code x) (mem_filter.mp (lab x hx)).1 (dvd x hx) (eq ▸ dvd y hy)
  have image_mem : O.image code⊆(fun K : Finset ℕ => K.filter (fun q => ∀p∈K,¬q∣p+1)) K := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact lab q hq
  have aOrd : (∏p∈O,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p)≤∏q∈(fun K : Finset ℕ => K.filter (fun q => ∀p∈K,¬q∣p+1)) K,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) (f q) := by
    calc _ ≤ ∏p∈O,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) (f (code p)) := prod_le_prod
          (fun p hp => zero_le_one.trans (one_cap (lempr p (sO hp)).two_le))
          (fun p hp => cap_anti (sizes _ (lab p hp)).1 (thresh p hp))
         _ = ∏q∈O.image code,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) (f q) := (prod_image (f:=fun q : ℕ => (fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) (f q)) inj).symm
         _ ≤ _ := prod_le_prod_of_subset_of_one_le image_mem
           (fun _ h => zero_le_one.trans (one_cap (sizes _ (image_mem h)).1))
           (fun _ h _ => one_cap (sizes _ h).1)
  have vt : Vt⊆Q\K := sT.trans subH
  have aT : (∏p∈Vt,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p)≤(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) g^t := by
    have card : Vt.card≤t := by
      calc _ = ∑_∈Vt,(1:ℕ) := by simp
           _ ≤ ∑p∈Vt,v p := sum_le_sum (fun p hp => (mixed p (sT hp)).resolve_left (mem_filter.mp hp).2)
           _ ≤ ∑p∈Q\K,v p := sum_le_sum_of_subset_of_nonneg vt (fun _ _ _ => Nat.zero_le _)
           _ ≤ _ := budget
    calc _ ≤ ∏_∈Vt,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) g := prod_le_prod
           (fun p hp => zero_le_one.trans (one_cap (lempr p (sT hp)).two_le))
           (fun p hp => cap_anti gsize.1 (by simpa only [dif_neg (mem_filter.mp hp).2] using minimum p (sT hp)))
         _ = (fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) g^Vt.card := by simp only [Finset.prod_const]
         _ ≤ _ := pow_le_pow_right₀ (one_cap gsize.1) card
  have op : 0≤∏q∈(fun K : Finset ℕ => K.filter (fun q => ∀p∈K,¬q∣p+1)) K,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) (f q) := prod_nonneg (fun _ h => zero_le_one.trans (one_cap (sizes _ h).1))
  have tp : 0≤∏p∈Vt,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p := prod_nonneg (fun p h => zero_le_one.trans (one_cap (lempr p (sT h)).two_le))
  have hpBound := mul_le_mul aOrd aT tp op
  have st : (∏p∈O,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p)*(∏p∈Vt,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p)=∏p∈H,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p := prod_filter_mul_prod_filter_not _ _ _
  rw [st] at hpBound
  let U := M.filter (fun p => p<2^29-1)
  let V := M.filter (fun p => ¬p<2^29-1)
  have sm : U⊆J := by
    intro p hp
    obtain ⟨hm,lt⟩:=mem_filter.mp hp
    obtain ⟨e,eq⟩:=mp p hm
    have h:=mers p (small_mersenne (valid p (mem_sdiff.mp (subM hm)).1).1 eq lt)
    have rest:=ok p (subM hm)
    exact ((h.resolve_left rest.1).resolve_left rest.2.1).resolve_right (not_lt_of_ge rest.2.2)
  have hU := prod_le_prod_of_subset_of_one_le (f:=(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1))) sm
    (fun _ hx => zero_le_one.trans (one_cap (Jpos _ (sm hx)))) (fun _ hx _ => one_cap (Jpos _ hx))
  have hV := tail_bound V.card V (2^29-1) rfl (by decide)
    (fun p hp => by have := (mem_filter.mp hp).2; omega)
    (fun p hp q hq lt => by
      obtain ⟨e,he⟩:=mp p (mem_filter.mp hp).1
      obtain ⟨d,hd⟩:=mp q (mem_filter.mp hq).1
      have ed : e<d := by
        by_contra! h
        have pr := Nat.pow_le_pow_right (by decide : (0:ℕ)<2) h
        omega
      have fit := Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (show e+1≤d by omega)
      rw [pow_succ] at fit
      omega)
  have tiny : (∏p∈V,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p)≤(536870912/536870908:ℚ) := by
    exact hV.trans (by norm_num)
  have msplit : (∏p∈U,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p)*(∏p∈V,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p)=∏p∈M,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p := prod_filter_mul_prod_filter_not _ _ _
  have mpos : 0≤∏p∈V,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p := prod_nonneg (fun p hp => zero_le_one.trans
    (one_cap (valid p (mem_sdiff.mp (subM (mem_filter.mp hp).1)).1).1.two_le))
  have jp : 0≤∏p∈J,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p := prod_nonneg (fun p hp => zero_le_one.trans (one_cap (Jpos p hp)))
  have mB := mul_le_mul hU tiny mpos jp
  rw [msplit] at mB
  have zeroM : 0≤∏p∈M,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p := prod_nonneg (fun p hp => zero_le_one.trans
    (one_cap (valid p (mem_sdiff.mp (subM hp)).1).1.two_le))
  have zeroRoots : 0≤(∏q∈(fun K : Finset ℕ => K.filter (fun q => ∀p∈K,¬q∣p+1)) K,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) (f q))*(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) g^t := mul_nonneg op (pow_nonneg (zero_le_one.trans (one_cap gsize.1)) _)
  exact estimate.trans (mul_le_mul_of_nonneg_left (mul_le_mul hpBound mB zeroM zeroRoots)
    (prod_nonneg fun p hp => by positivity))

end E5RemainderLeaves

namespace BinarySourceComponent

open Finset

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- Group the simple primes descending from one divisor C of the binary source. -/
theorem component_set {P : Finset ℕ} {C S D : ℕ} (hCS : C ∣ S)
    (unique : ∀ q ∈ P, ∀ r ∈ P, ∀ s ∈ P, q ∣ r+1 → q ∣ s+1 → r=s)
    (separate : ∀ q ∈ P, q ∣ S → ∀ r ∈ P, ¬q ∣ r+1)
    (seeds : ∀ q ∈ P, q ∣ D → ¬q ∣ S)
    (reserved : ∀ q ∈ P, q ∣ D → ∀ r ∈ P, ¬q ∣ r+1) :
    ∃ T : Finset ℕ, T ⊆ P ∧
      (∀ q ∈ P, q ∣ S → (q ∈ T ↔ q ∣ C)) ∧
      (∀ q ∈ P, ∀ r ∈ P, q ∣ r+1 → (q ∈ T ↔ r ∈ T)) ∧
      (∀ q ∈ P, q ∣ D → q ∉ T) ∧
      (∀ q ∈ T, q ∣ C ∨ ∃ r ∈ T, q ∣ r+1) := by
  classical
  let edge : ℕ → ℕ → Prop := fun r q => r ∈ P ∧ q ∈ P ∧ q ∣ r+1
  let reachable : ℕ → Prop := fun q =>
    ∃ r ∈ P, r ∣ C ∧ Relation.ReflTransGen edge r q
  let T := P.filter reachable
  have hTP : T ⊆ P := Finset.filter_subset _ _
  have inc {q} (hq : q ∈ T) : q ∣ C ∨ ∃ r ∈ T, q ∣ r+1 := by
    obtain ⟨_,x,hx,hxc,path⟩ := Finset.mem_filter.mp hq
    cases path with
    | refl => exact Or.inl hxc
    | tail prev step =>
      exact Or.inr ⟨_, Finset.mem_filter.mpr ⟨step.1,x,hx,hxc,prev⟩,step.2.2⟩
  refine ⟨T,hTP,?_,?_,?_,fun _ h => inc h⟩
  · intro q hq hroot
    constructor
    · intro h
      rcases inc h with h | ⟨r,hr,hd⟩
      · exact h
      · exact False.elim (separate q hq hroot r (hTP hr) hd)
    · intro h
      exact Finset.mem_filter.mpr ⟨hq,q,hq,h,Relation.ReflTransGen.refl⟩
  · intro q hq r hr hqr
    constructor
    · intro ht
      rcases inc ht with root | ⟨s,hs,hqs⟩
      · exact False.elim (separate q hq (root.trans hCS) r hr hqr)
      · exact (unique q hq s (hTP hs) r hr hqs hqr) ▸ hs
    · intro ht
      obtain ⟨_,x,hx,hxc,path⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨hq,x,hx,hxc,path.tail ⟨hr,hq,hqr⟩⟩
  · intro q hq hD ht
    rcases inc ht with root | ⟨r,hr,hqr⟩
    · exact seeds q hq hD (root.trans hCS)
    · exact reserved q hq hD r (hTP hr) hqr

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- After grouping, only two and three can occur outside the simple component. -/
theorem component_primes {P T : Finset ℕ} {C S : ℕ} (hCS : C ∣ S)
    (hTP : T ⊆ P)
    (rootMem : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → q ∣ S → q ∈ P)
    (childMem : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → ∀ r ∈ P, q ∣ r+1 → q ∈ P)
    (roots : ∀ q ∈ P, q ∣ S → (q ∈ T ↔ q ∣ C))
    (edge : ∀ q ∈ P, ∀ r ∈ P, q ∣ r+1 → (q ∈ T ↔ r ∈ T))
    (incoming : ∀ q ∈ T, q ∣ C ∨ ∃ r ∈ T, q ∣ r+1)
    {q : ℕ} (pr : q.Prime) (h2 : q ≠ 2) (h3 : q ≠ 3) :
    q ∣ C * ∏ r ∈ T, (r+1) ↔ q ∈ T := by
  constructor
  · intro hd
    rcases pr.dvd_mul.mp hd with hc | hp
    · have hs := hc.trans hCS
      exact (roots q (rootMem q pr h2 h3 hs) hs).mpr hc
    · obtain ⟨r,hr,hrd⟩ := (pr.prime.dvd_finsetProd_iff _).mp hp
      exact (edge q (childMem q pr h2 h3 r (hTP hr) hrd) r (hTP hr) hrd).mpr hr
  · intro h
    rcases incoming q h with hc | ⟨r,hr,hrd⟩
    · exact hc.mul_right _
    · exact (hrd.trans (Finset.dvd_prod_of_mem (fun r : ℕ => r+1) hr)).mul_left _

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- Factor a component product into its powers of two and three and its simple primes. -/
theorem component_factorization {X : ℕ} {T : Finset ℕ} (hX : X ≠ 0)
    (two : 2 ∣ X) (three : 3 ∣ X)
    (entries : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (support : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → (q ∣ X ↔ q ∈ T))
    (simple : ∀ p ∈ T, ¬p^2 ∣ X)
    (hprod : ∏ p ∈ X.primeFactors, p ^ X.factorization p = X) :
    X = 2^X.factorization 2 * 3^X.factorization 3 * ∏ p ∈ T, p := by
  classical
  have ht2 : 2 ∉ T := fun h => (entries 2 h).2.1 rfl
  have ht3 : 3 ∉ T := fun h => (entries 3 h).2.2 rfl
  have heq : X.primeFactors = insert 2 (insert 3 T) := by
    ext p
    by_cases h2 : p = 2
    · subst p
      simp [Nat.mem_primeFactors, Nat.prime_two, two, hX]
    by_cases h3 : p = 3
    · subst p
      simp [Nat.mem_primeFactors, Nat.prime_three, three, hX]
    simp only [Finset.mem_insert, h2, h3, false_or]
    constructor
    · intro h
      obtain ⟨hpp,hpd,_⟩ := Nat.mem_primeFactors.mp h
      exact (support p hpp h2 h3).mp hpd
    · intro h
      have hp := (entries p h).1
      exact Nat.mem_primeFactors.mpr ⟨hp,(support p hp h2 h3).mpr h,hX⟩
  have hsimple : ∀ p ∈ T, X.factorization p = 1 := by
    intro p hp
    obtain ⟨pr,h2,h3⟩ := entries p hp
    have pos := pr.factorization_pos_of_dvd hX ((support p pr h2 h3).mpr hp)
    have small : ¬ 2 ≤ X.factorization p := fun h =>
      simple p hp ((pr.pow_dvd_iff_le_factorization hX).mpr h)
    omega
  have hp : (∏ p ∈ T, p^X.factorization p) = ∏ p ∈ T, p :=
    Finset.prod_congr rfl fun p h => by rw [hsimple p h, pow_one]
  have hn : 2 ∉ insert 3 T := by simp [ht2]
  rw [heq, Finset.prod_insert hn, Finset.prod_insert ht3, hp] at hprod
  simpa only [mul_assoc] using hprod.symm

end BinarySourceComponent

namespace EvenLayer
open Finset
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem source_coprime {S C D : ℕ} {P : Finset ℕ} (hCD : C*D∣S)
    (simple : ∀ q∈P, ¬q*q∣S) {q : ℕ} (hq : q∈P) (hc : q∣C) : ¬q∣D :=
  fun hd => simple q hq ((mul_dvd_mul hc hd).trans hCD)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem component_disjoint {S C D : ℕ} {P T U : Finset ℕ}
    (hp : ∀ q∈P, q.Prime ∧ q≠2) (hT : T⊆P) (hU : U⊆P)
    (cs : C∣S) (ds : D∣S) (cd : C*D∣S)
    (simple : ∀ q∈P, ¬q*q∣S)
    (unique : ∀ q∈P, ∀ p∈P, ∀ r∈P, q∣p+1 → q∣r+1 → p=r)
    (tr : ∀ q∈P, q∣S → (q∈T ↔ q∣C)) (ur : ∀ q∈P, q∣S → (q∈U ↔ q∣D))
    (ti : ∀ q∈T, q∣C ∨ ∃ r∈T,q∣r+1) (ui : ∀ q∈U, q∣D ∨ ∃ r∈U,q∣r+1) :
    Disjoint T U := by
  classical
  apply Finset.disjoint_left.mpr
  intro p pt pu
  let V := T∩U
  have vne : V.Nonempty := ⟨p,Finset.mem_inter.mpr ⟨pt,pu⟩⟩
  let q := V.max' vne
  have qV : q∈V := V.max'_mem vne
  obtain ⟨qt,qu⟩ := Finset.mem_inter.mp qV
  have qp := hT qt
  by_cases root : q∣S
  · exact source_coprime cd simple qp ((tr q qp root).mp qt) ((ur q qp root).mp qu)
  · obtain ⟨r,rt,rd⟩ := (ti q qt).resolve_left (fun v => root (v.trans cs))
    obtain ⟨w,wu,wd⟩ := (ui q qu).resolve_left (fun v => root (v.trans ds))
    have eq := unique q qp r (hT rt) w (hU wu) rd wd
    have rV : r∈V := Finset.mem_inter.mpr ⟨rt,eq ▸ wu⟩
    have max : r≤q := V.le_max' r rV
    have grow := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le
      (hp q qp).1 (hp q qp).2 (hp r (hT rt)).1 (hp r (hT rt)).2 rd
    have qq := (hp q qp).1.two_le
    omega

end EvenLayer
namespace ForestMersenneTail

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (geom_bound)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem progression {q b : ℕ} (hq : q.Prime) (hb : Odd b) (hb3 : 3 ≤ b)
    (hsize : 2^b < q) (hm : ∃ e, q+1 = 2^e) :
    ∃ j : ℕ, q+1 = (4*2^b)*4^j := by
  obtain ⟨e,he⟩ := hm
  have h8 : 8 ≤ 2^b := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hb3
  have hbe : b < e := by
    by_contra! h
    have h' := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  have heodd : Odd e := by
    rcases Nat.even_or_odd e with ev | od
    · obtain ⟨k,hk⟩ := ev
      have hz : (2:ZMod 3)^e = 1 := by
        rw [show e=2*k by omega,pow_mul,show (2:ZMod 3)^2=1 by decide,one_pow]
      have hqz : (q:ZMod 3)+1 = (2:ZMod 3)^e := by
        simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using
          congrArg (fun n : ℕ => (n : ZMod 3)) he
      have hd : 3 ∣ q := (ZMod.natCast_eq_zero_iff _ _).mp (by linear_combination hqz + hz)
      have hq3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd
      omega
    · exact od
  have bb := Nat.odd_iff.mp hb
  have ee := Nat.odd_iff.mp heodd
  let j := (e-b-2)/2
  have hade : e=b+2+2*j := by dsimp [j]; omega
  refine ⟨j,?_⟩
  rw [he,hade,pow_add,pow_add,pow_mul]
  norm_num
  ring

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- The Graham bound on a set of Mersenne leaves strictly above a binary threshold.
The exponents are odd, so the admissible powers form a progression of ratio four. -/
theorem leaf_bound {b : ℕ} (hb : Odd b) (hb3 : 3 ≤ b) (L : Finset ℕ)
    (leaves : ∀ q ∈ L, q.Prime ∧ 2^b < q ∧ ∃ e, q+1=2^e) :
    (∏ q ∈ L, (((q:ℚ)+1)/(q-1:ℚ))) ≤
      (4*(2:ℚ)^b)/(4*(2:ℚ)^b-3) := by
  classical
  have witnesses : ∀ q ∈ L, ∃ j : ℕ, q+1=(4*2^b)*4^j := fun q hq =>
    progression (leaves q hq).1 hb hb3 (leaves q hq).2.1 (leaves q hq).2.2
  choose! J hJ using witnesses
  let f (j : ℕ) : ℚ := (4*(2:ℚ)^b*4^j)/(4*(2:ℚ)^b*4^j-2)
  have hinj : Set.InjOn J L := by
    intro q hq q' hq' he
    have h := hJ q hq
    rw [he, ←hJ q' hq'] at h
    omega
  calc
    _ = ∏ q ∈ L, f (J q) := by
      apply Finset.prod_congr rfl
      intro q hq
      have he : (q:ℚ)+1=4*2^b*4^(J q) := by exact_mod_cast hJ q hq
      have he' : (q:ℚ)-1=4*2^b*4^(J q)-2 := by linarith
      simp only [f,he,he']
    _ = ∏ j ∈ L.image J, f j := (Finset.prod_image hinj).symm
    _ ≤ _ := by
      have h := geom_bound (v := 4*2^b) (z := 4) (c := 2) (by decide)
        (L.image J).card (L.image J) 0 rfl (by
          have h := Nat.one_le_pow b 2 (by decide)
          simpa using (show 4 ≤ 4*2^b by omega)) (fun _ _ => Nat.zero_le _)
      simpa [f, show (2:ℚ)+1=3 by norm_num] using h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem required_exceeds (B : ℚ) (hB : 8 ≤ B) (u : ℕ) (hu : 2 ≤ u) :
    4*B/(4*B-3) < (1+1/B)/(1+1/B^u) := by
  have hBpos : 0 < B := by linarith
  have hfirst : 4*B/(4*B-3) < (1+1/B)/(1+1/B^2) := by
    apply (div_lt_div_iff₀ (by linarith) (by positivity)).mpr
    have he : 4*B*(1+1/B^2)=4*B+4/B := by field_simp
    have he' : (1+1/B)*(4*B-3)=4*B+1-3/B := by field_simp; ring
    rw [he,he']
    have hseven : 7/B < 1 := (div_lt_one hBpos).mpr (by linarith)
    simp only [div_eq_mul_inv] at hseven ⊢
    linarith
  apply hfirst.trans_le
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  have hi := one_div_le_one_div_of_le (by positivity : 0 < B^2)
    (pow_le_pow_right₀ (show 1 ≤ B by linarith) hu)
  linarith

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- A zero-valuation component supported by an odd geometric block cannot
attain its required abundance using only Mersenne terminal primes. -/
theorem no_zero_component {b u : ℕ} (hb : Odd b) (hb3 : 3 ≤ b) (hu : 2 ≤ u)
    (L : Finset ℕ) (A : ℚ)
    (value : A=(1+1/(2:ℚ)^b)/(1+1/((2:ℚ)^b)^u))
    (leaves : ∀ q ∈ L, q.Prime ∧ ∃ e : ℕ, q+1=2^e)
    (factor_le : ∀ q ∈ L, 1+1/(q:ℚ) ≤ A)
    (graham : A ≤ ∏ q ∈ L, (((q:ℚ)+1)/(q-1:ℚ))) : False := by
  let B : ℚ := (2:ℚ)^b
  have hB : 8 ≤ B := by
    calc (8:ℚ) = (2:ℚ)^3 := by norm_num
         _ ≤ B := pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) hb3
  have hBpos : 0 < B := by linarith
  change A=(1+1/B)/(1+1/B^u) at value
  have hrequired : A < 1+1/B := by
    rw [value]
    apply div_lt_self (by positivity)
    have hi : 0 < 1/B^u := by positivity
    linarith
  have hlarge : ∀ q ∈ L, 2^b < q := by
    intro q hq
    by_contra! hsmall
    have hqpos : 0 < (q:ℚ) := by exact_mod_cast (leaves q hq).1.pos
    have hqB : (q:ℚ) ≤ B := by dsimp [B]; exact_mod_cast hsmall
    have hi := one_div_le_one_div_of_le hqpos hqB
    linarith [factor_le q hq]
  have ht := leaf_bound hb hb3 L (fun q hq =>
    ⟨(leaves q hq).1, hlarge q hq, (leaves q hq).2⟩)
  have hA : A ≤ 4*B/(4*B-3) := graham.trans ht
  have hn := required_exceeds B hB u hu
  linarith

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (exists_child path_bound two_mul_le one_add_le_B B_step two_pow_of_no_odd_prime)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- A component closed under all odd successor factors has no available
geometric block with zero factors of three. -/
theorem no_zero_forest {b u : ℕ} (hb : Odd b) (hb3 : 3 ≤ b) (hu : 2 ≤ u)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2)
    (closed : ∀ p ∈ Q, ∀ q, q.Prime → q ≠ 2 → q ∣ p+1 → q ∈ Q)
    (unique : ∀ q ∈ Q, ∀ p ∈ Q, ∀ r ∈ Q, q ∣ p+1 → q ∣ r+1 → p=r) :
    (∏ p ∈ Q, (1+1/(p:ℚ))) ≠ (1+1/(2:ℚ)^b)/(1+1/((2:ℚ)^b)^u) := by
  classical
  intro value
  obtain ⟨g,hg⟩ := exists_child (∅ : Finset ℕ)
  let β (p : ℕ) : ℚ := ((p:ℚ)+1)/(p-1:ℚ)
  let L := Q.filter (fun q => g q ∉ Q)
  have positive (p : ℕ) (hp : p ∈ Q) : 0 < p := (hQ p hp).1.pos
  have path := path_bound g β Q.card Q rfl positive
    (fun p hp hc => by
      have h := two_mul_le (hQ _ hc).1 (hQ _ hc).2 (hQ p hp).1 (hQ p hp).2 (hg p).1
      have := (hQ _ hc).1.two_le
      omega)
    (fun p hp r hr hc he => unique (g p) hc p hp r hr (hg p).1 (he ▸ (hg r).1))
    (fun p hp => one_add_le_B (hQ p hp).1.two_le)
    (fun p hp hc => B_step (hQ _ hc).1.two_le
      (two_mul_le (hQ _ hc).1 (hQ _ hc).2 (hQ p hp).1 (hQ p hp).2 (hg p).1))
  have hleaves : ∀ q ∈ L, q.Prime ∧ ∃ e, q+1=2^e := by
    intro q hq
    obtain ⟨hQq,hgq⟩ := Finset.mem_filter.mp hq
    have hg1 : g q=1 := by
      by_contra hn
      obtain ⟨hprime,hodd,_⟩ := (hg q).2.2.1 hn
      exact hgq (closed q hQq (g q) hprime hodd (hg q).1)
    refine ⟨(hQ _ hQq).1, two_pow_of_no_odd_prime ?_⟩
    intro c hc hc2 hcd
    exact Finset.notMem_empty c ((hg q).2.1 hg1 c hc hc2 hcd)
  apply no_zero_component hb hb3 hu L _ value hleaves _ path
  intro q hq
  have hQq := (Finset.mem_filter.mp hq).1
  have hp : ({q} : Finset ℕ) ⊆ Q := by simpa using hQq
  have h := Finset.prod_le_prod_of_subset_of_one_le (f := fun i : ℕ => 1+1/(i:ℚ)) hp
    (fun i _ => by positivity) (fun i _ _ => by
      have h : 0 ≤ 1/(i:ℚ) := by positivity
      linarith)
  simpa using h

end ForestMersenneTail

namespace ForestMersenneTail

open scoped BigOperators

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- On the even binary layer a component with zero ternary valuation has
a specific terminal Mersenne prime, not just a lower bound on its leaves. -/
theorem forced_even_leaf {b u : ℕ} (hb : Even b) (hb3 : 3≤b) (hu : 2≤u)
    (L : Finset ℕ) (A : ℚ)
    (value : A=(1+1/(2:ℚ)^b)/(1+1/((2:ℚ)^b)^u))
    (leaves : ∀ q∈L, q.Prime ∧ ∃ e : ℕ, q+1=2^e)
    (factor_le : ∀ q∈L, 1+1/(q:ℚ)≤A)
    (graham : A≤∏ q∈L,(((q:ℚ)+1)/(q-1:ℚ))) :
    2^(b+1)-1 ∈ L := by
  by_contra absent
  let B : ℚ := (2:ℚ)^b
  have hB : 8≤B := by
    calc (8:ℚ)=(2:ℚ)^3 := by norm_num
         _ ≤ B := pow_le_pow_right₀ (by norm_num) hb3
  have hpos : 0<B := by linarith
  change A=(1+1/B)/(1+1/B^u) at value
  have hrequired : A<1+1/B := by
    rw [value]
    apply div_lt_self (by positivity)
    have hi : 0<1/B^u := by positivity
    linarith
  have first {q} (hq : q∈L) : 2^b<q := by
    by_contra! small
    have qpos : 0<(q:ℚ) := by exact_mod_cast (leaves q hq).1.pos
    have qle : (q:ℚ)≤B := by dsimp [B]; exact_mod_cast small
    have inv := one_div_le_one_div_of_le qpos qle
    linarith [factor_le q hq]
  have large {q} (hq : q∈L) : 2^(b+1)<q := by
    obtain ⟨e,he⟩ := (leaves q hq).2
    have qb := first hq
    have low : b<e := by
      by_contra! bh
      have pw := Nat.pow_le_pow_right (by decide : 0<2) bh
      omega
    by_contra! limit
    have high : e≤b+1 := by
      by_contra! eh
      have pw := Nat.pow_le_pow_right (by decide : 0<2) (show b+1+1≤e by omega)
      have bp : 0<2^(b+1) := by positivity
      rw [pow_succ] at pw
      omega
    have eq : e=b+1 := by omega
    rw [eq] at he
    exact absent ((show q=2^(b+1)-1 by omega) ▸ hq)
  have bo : Odd (b+1) := by obtain ⟨k,hk⟩:=hb; exact ⟨k,by omega⟩
  have atNext := leaf_bound bo (by omega) L
    (fun q hq => ⟨(leaves q hq).1,large hq,(leaves q hq).2⟩)
  rw [pow_succ] at atNext
  change (∏ q∈L,(((q:ℚ)+1)/(q-1:ℚ)))≤(4*(B*2))/(4*(B*2)-3) at atNext
  have monotone : (4*(B*2))/(4*(B*2)-3)≤4*B/(4*B-3) := by
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith
  have upper := (graham.trans atNext).trans monotone
  have lower := required_exceeds B hB u hu
  linarith

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (exists_child path_bound two_mul_le one_add_le_B B_step two_pow_of_no_odd_prime)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem forced_even_forest {b u : ℕ} (hb : Even b) (hb3 : 3 ≤ b) (hu : 2 ≤ u)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2)
    (closed : ∀ p ∈ Q, ∀ q, q.Prime → q ≠ 2 → q ∣ p+1 → q ∈ Q)
    (unique : ∀ q ∈ Q, ∀ p ∈ Q, ∀ r ∈ Q, q ∣ p+1 → q ∣ r+1 → p=r)
    (value : (∏ p ∈ Q, (1+1/(p:ℚ))) = (1+1/(2:ℚ)^b)/(1+1/((2:ℚ)^b)^u)) :
    2^(b+1)-1 ∈ Q := by
  classical
  obtain ⟨g,hg⟩ := exists_child (∅ : Finset ℕ)
  let β (p : ℕ) : ℚ := ((p:ℚ)+1)/(p-1:ℚ)
  let L := Q.filter (fun q => g q ∉ Q)
  have positive (p : ℕ) (hp : p ∈ Q) : 0 < p := (hQ p hp).1.pos
  have path := path_bound g β Q.card Q rfl positive
    (fun p hp hc => by
      have h := two_mul_le (hQ _ hc).1 (hQ _ hc).2 (hQ p hp).1 (hQ p hp).2 (hg p).1
      have := (hQ _ hc).1.two_le
      omega)
    (fun p hp r hr hc he => unique (g p) hc p hp r hr (hg p).1 (he ▸ (hg r).1))
    (fun p hp => one_add_le_B (hQ p hp).1.two_le)
    (fun p hp hc => B_step (hQ _ hc).1.two_le
      (two_mul_le (hQ _ hc).1 (hQ _ hc).2 (hQ p hp).1 (hQ p hp).2 (hg p).1))
  have hleaves : ∀ q ∈ L, q.Prime ∧ ∃ e, q+1=2^e := by
    intro q hq
    obtain ⟨hQq,hgq⟩ := Finset.mem_filter.mp hq
    have hg1 : g q=1 := by
      by_contra hn
      obtain ⟨hprime,hodd,_⟩ := (hg q).2.2.1 hn
      exact hgq (closed q hQq (g q) hprime hodd (hg q).1)
    refine ⟨(hQ _ hQq).1, two_pow_of_no_odd_prime ?_⟩
    intro c hc hc2 hcd
    exact Finset.notMem_empty c ((hg q).2.1 hg1 c hc hc2 hcd)
  apply (show L ⊆ Q from Finset.filter_subset _ _)
  apply forced_even_leaf hb hb3 hu L _ value hleaves _ path
  intro q hq
  have hQq := (Finset.mem_filter.mp hq).1
  have hp : ({q} : Finset ℕ) ⊆ Q := by simpa using hQq
  have h := Finset.prod_le_prod_of_subset_of_one_le (f := fun i : ℕ => 1+1/(i:ℚ)) hp
    (fun i _ => by positivity) (fun i _ _ => by
      have h : 0 ≤ 1/(i:ℚ) := by positivity
      linarith)
  simpa using h


set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- When three divides the candidate Mersenne exponent, the exceptional
terminal is composite. -/
theorem exceptional_composite {b : ℕ} (hb : 3≤b) (hd : 3∣b+1) :
    ¬Nat.Prime (2^(b+1)-1) := by
  intro pr
  obtain ⟨k,hk⟩ := hd
  have hpow : (2:ZMod 7)^(b+1)=1 := by
    rw [hk,pow_mul,show (2:ZMod 7)^3=1 by decide,one_pow]
  have pos : 1≤(2:ℕ)^(b+1) := Nat.one_le_pow _ _ (by decide)
  have hz : ((2^(b+1)-1 : ℕ) : ZMod 7)=0 := by
    rw [Nat.cast_sub pos,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,hpow,sub_self]
  have div := (ZMod.natCast_eq_zero_iff _ 7).mp hz
  have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) pr).mp div
  have big : (2:ℕ)^4 ≤ 2^(b+1) := Nat.pow_le_pow_right (by decide) (by omega)
  norm_num at big
  omega

end ForestMersenneTail

namespace EvenLayer

open Finset

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- The quotient lies strictly between two consecutive dyadic thresholds.
This pins down the binary valuation in a component with no ternary charge. -/
theorem dyadic_exponent {b u C t : ℕ} (hb : 1≤b) (hu : 2≤u)
    (shape : C*(2^b+1)=2^(b*u)+1) (low : C≤2^t) (high : 2^t≤2*C) :
    t=b*(u-1) := by
  let d := b*(u-1)
  let B := (2:ℕ)^b
  let Y := (2:ℕ)^d
  have split : b*u=b+d := by
    dsimp [d]
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show u≠0 by omega)
    rw [hk,Nat.succ_sub_one,Nat.mul_succ,Nat.add_comm]
  have geom : C*(B+1)=B*Y+1 := by
    simpa only [split,pow_add,B,Y] using shape
  have ypos : 1<Y := by
    have dp : 1≤d := Nat.mul_pos (by omega) (by omega)
    exact Nat.pow_le_pow_right (by decide : 0<2) dp
  have bpos : 1≤B := Nat.one_le_pow b 2 (by decide)
  have below : C<Y := by
    by_contra! hy
    have mult := Nat.mul_le_mul_right (B+1) hy
    nlinarith only [geom,mult,ypos]
  have above : Y<2*C := by
    by_contra! hc
    have mult := Nat.mul_le_mul_right (B+1) hc
    have m := Nat.mul_le_mul_right Y bpos
    nlinarith only [geom,mult,m]
  change t=d
  rcases lt_trichotomy t d with h | e | h
  · have shift := Nat.pow_le_pow_right (by decide : 0<2) (show t+1≤d by omega)
    rw [pow_succ] at shift
    change 2^t*2≤Y at shift
    omega
  · exact e
  · have shift := Nat.pow_le_pow_right (by decide : 0<2) (show d+1≤t by omega)
    rw [pow_succ] at shift
    change Y*2≤2^t at shift
    omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem dyadic_value {b u C t : ℕ} (hb : 1≤b) (hu : 2≤u)
    (shape : C*(2^b+1)=2^(b*u)+1) (low : C≤2^t) (high : 2^t≤2*C) :
    (2:ℚ)^t/(C:ℚ)=(1+1/(2:ℚ)^b)/(1+1/((2:ℚ)^b)^u) := by
  rw [dyadic_exponent hb hu shape low high]
  let B := (2:ℚ)^b
  let Y := (2:ℚ)^(b*(u-1))
  have bp : 0<B := by dsimp [B]; positivity
  have cp : 0<(C:ℚ) := by
    have hn : C≠0 := by rintro rfl; simp at shape
    exact_mod_cast Nat.pos_of_ne_zero hn
  have split : b*(u-1)+b=b*u := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show u≠0 by omega)
    rw [hk,Nat.succ_sub_one,Nat.mul_succ]
  have YB : Y*B=B^u := by
    rw [show Y*B=(2:ℚ)^(b*(u-1)+b) by rw [pow_add],split,pow_mul]
  have cs : (C:ℚ)*(B+1)=B^u+1 := by
    dsimp [B]
    rw [←pow_mul]
    exact_mod_cast shape
  change Y/(C:ℚ)=(1+1/B)/(1+1/B^u)
  have bu : 0<B^u := pow_pos bp _
  have bu1 : 0<B^u+1 := by positivity
  rw [show 1+1/B=(B+1)/B by field_simp,show 1+1/B^u=(B^u+1)/B^u by field_simp]
  have eq : Y*B*(B^u+1)=(C:ℚ)*(B+1)*B^u := by rw [YB,cs]; ring
  field_simp
  linear_combination eq

end EvenLayer
namespace EightSharedFactors

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts S_sq prime_dvd_prime_pow prod_primeFactors_pow_self)
open BinarySourceComponent (component_primes component_factorization)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem away_six {q : ℕ} (hq : q.Prime) (h2 : q≠2) (h3 : q≠3) : ¬q∣6 := by
  intro h
  change q ∣ 2*3 at h
  rcases hq.dvd_mul.mp h with h | h
  · exact h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
  · exact h3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem component_factor_all {X : ℕ} {T : Finset ℕ} (hX : X≠0)
    (entries : ∀ q∈T, q.Prime ∧ q≠2 ∧ q≠3)
    (support : ∀ q, q.Prime → q≠2 → q≠3 → (q∣X ↔ q∈T))
    (simple : ∀ q∈T, ¬q^2∣X) :
    X = 2^X.factorization 2 * 3^X.factorization 3 * ∏ q∈T,q := by
  have h6 : 6*X≠0 := Nat.mul_ne_zero (by decide) hX
  have s6 (q : ℕ) (hq : q.Prime) (h2 : q≠2) (h3 : q≠3) : q∣6*X ↔ q∈T := by
    rw [hq.dvd_mul, or_iff_right (away_six hq h2 h3)]
    exact support q hq h2 h3
  have sim6 (q : ℕ) (hq : q∈T) : ¬q^2∣6*X := by
    obtain ⟨hpr,h2,h3⟩ := entries q hq
    have cop := (hpr.coprime_iff_not_dvd.mpr (away_six hpr h2 h3)).pow_left 2
    exact fun hd => simple q hq (cop.dvd_of_dvd_mul_left hd)
  have h := component_factorization h6 ((by decide : 2∣6).mul_right X)
    ((by decide : 3∣6).mul_right X) entries s6 sim6 (prod_primeFactors_pow_self h6)
  have hv (p : ℕ) (hp : (6:ℕ).factorization p=1) :
      (6*X).factorization p=X.factorization p+1 := by
    rw [Nat.factorization_mul (by decide) hX, Finsupp.add_apply, hp]; omega
  rw [hv 2 (by decide +kernel), hv 3 (by decide +kernel), pow_succ, pow_succ] at h
  nlinarith only [h]


end EightSharedFactors
namespace ElevenEight
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_primeFactors_pow_self two_mul_le)
open BinarySourceComponent



set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem no_two_pow {p j : ℕ} (pr : p.Prime) (h : p≠2) :
    ¬p∣2^j := fun d => h ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow d))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem no_three_pow {p j : ℕ} (pr : p.Prime) (h : p≠3) :
    ¬p∣3^j := fun d => h ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp (pr.dvd_of_dvd_pow d))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem supported {a S : ℕ} {R : Finset ℕ} (h : ((∀p∈R,p.Prime ∧ p≠2 ∧ p≠3) ∧ (Disjoint R ({3,7,11,17,43,67,83,257,331,661} : Finset ℕ)) ∧ (5∈R) ∧ (S*257=2^a+1) ∧ (S*2^18*(∏p∈R,(p+1))=2^(a+1)*3^6*(∏p∈R,p)) ∧ ((∑p∈R,(p+1).factorization 3)≤6))) {q : ℕ}
    (qp : q.Prime) (n2 : q≠2) (n3 : q≠3) :
    q∣S*2^18*(∏p∈R,(p+1)) ↔ q∈R := by
  rw [h.2.2.2.2.1,qp.dvd_mul,qp.dvd_mul,or_iff_right (no_two_pow qp n2),or_iff_right (no_three_pow qp n3)]
  constructor
  · intro qd
    obtain ⟨p,hp,div⟩ := (qp.prime.dvd_finsetProd_iff _).mp qd
    exact ((Nat.prime_dvd_prime_iff_eq qp (h.1 p hp).1).mp div) ▸ hp
  · exact fun qh => dvd_prod_of_mem id qh

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem no_square {a S : ℕ} {R : Finset ℕ} (h : ((∀p∈R,p.Prime ∧ p≠2 ∧ p≠3) ∧ (Disjoint R ({3,7,11,17,43,67,83,257,331,661} : Finset ℕ)) ∧ (5∈R) ∧ (S*257=2^a+1) ∧ (S*2^18*(∏p∈R,(p+1))=2^(a+1)*3^6*(∏p∈R,p)) ∧ ((∑p∈R,(p+1).factorization 3)≤6))) {q : ℕ} (hq : q∈R) :
    ¬q*q∣S*2^18*(∏p∈R,(p+1)) := by
  obtain ⟨qp,n2,n3⟩ := h.1 q hq
  intro hd
  rw [h.2.2.2.2.1,←Finset.mul_prod_erase R (fun p => p) hq,mul_left_comm] at hd
  have one : q∣2^(a+1)*3^6*(∏p∈R.erase q,p) := Nat.dvd_of_mul_dvd_mul_left qp.pos hd
  rcases qp.dvd_mul.mp one with base|other
  · exact (qp.dvd_mul.mp base).elim (no_two_pow qp n2) (no_three_pow qp n3)
  · obtain ⟨p,inR,d⟩ := (qp.prime.dvd_finsetProd_iff _).mp other
    exact (ne_of_mem_erase inR) ((Nat.prime_dvd_prime_iff_eq qp (h.1 p (mem_of_mem_erase inR)).1).mp d).symm

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem forest_rules {a S : ℕ} {R : Finset ℕ} (h : ((∀p∈R,p.Prime ∧ p≠2 ∧ p≠3) ∧ (Disjoint R ({3,7,11,17,43,67,83,257,331,661} : Finset ℕ)) ∧ (5∈R) ∧ (S*257=2^a+1) ∧ (S*2^18*(∏p∈R,(p+1))=2^(a+1)*3^6*(∏p∈R,p)) ∧ ((∑p∈R,(p+1).factorization 3)≤6))) :
    (∀q,q.Prime → q≠2 → q≠3 → q∣S → q∈R) ∧
    (∀r∈R,∀q,q.Prime → q≠2 → q≠3 → q∣r+1 → q∈R) ∧
    (∀q∈R,∀r∈R,∀p∈R,q∣r+1 → q∣p+1 → r=p) ∧
    (∀q∈R,q∣S → ∀p∈R,¬q∣p+1) ∧
    (∀q∈R,¬q*q∣S) ∧
    (∀p∈R,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧
    (∀q∈R,q∣S ∨ ∃r∈R,q∣r+1) := by
  have root {q : ℕ} (qp : q.Prime) (n2 : q≠2) (n3 : q≠3) (d : q∣S) : q∈R :=
    (supported h qp n2 n3).mp ((d.mul_right _).mul_right _)
  have child {r q : ℕ} (hr : r∈R) (qp : q.Prime) (n2 : q≠2) (n3 : q≠3) (d : q∣r+1) : q∈R :=
    (supported h qp n2 n3).mp ((d.trans (dvd_prod_of_mem (fun r : ℕ => r+1) hr)).mul_left _)
  refine ⟨fun _ => root,fun _ hr _ => child hr,?_,?_,?_,?_,?_⟩
  · intro q hq r hr p hp dr dp
    by_contra diff
    have sub : ({r,p}:Finset ℕ)⊆R := by simpa [insert_subset_iff] using And.intro hr hp
    have both := prod_dvd_prod_of_subset {r,p} R (fun x : ℕ => x+1) sub
    rw [prod_pair diff] at both
    exact no_square h hq (((mul_dvd_mul dr dp).trans both).mul_left _)
  · intro q hq dr p hp dp
    exact no_square h hq (mul_dvd_mul (dr.mul_right _) (dp.trans (dvd_prod_of_mem (fun p : ℕ => p+1) hp)))
  · intro q hq dq
    exact no_square h hq ((dq.mul_right _).mul_right _)
  · intro p hp q qp n2 n3 d square
    exact no_square h (child hp qp n2 n3 d) (((show q*q∣p+1 by simpa [pow_two] using square).trans
      (dvd_prod_of_mem (fun p : ℕ => p+1) hp)).mul_left _)
  · intro q hq
    obtain ⟨qp,n2,n3⟩ := h.1 q hq
    have had := (supported h qp n2 n3).mpr hq
    rcases qp.dvd_mul.mp had with first|second
    · exact Or.inl ((qp.dvd_mul.mp first).resolve_right (no_two_pow qp n2))
    · exact Or.inr ((qp.prime.dvd_finsetProd_iff _).mp second)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem amount_mono {U V : Finset ℕ} (inc : U⊆V) (positive : ∀p∈V,0<p) : (fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) U≤(fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) V := by
  apply prod_le_prod_of_subset_of_one_le inc
  · intro p hp
    exact div_nonneg (by positivity) (by positivity)
  · intro p hp _
    exact (one_le_div (show (0:ℚ)<p by exact_mod_cast positive p hp)).2 (by linarith)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem amount_whole {a S : ℕ} {R : Finset ℕ} (h : ((∀p∈R,p.Prime ∧ p≠2 ∧ p≠3) ∧ (Disjoint R ({3,7,11,17,43,67,83,257,331,661} : Finset ℕ)) ∧ (5∈R) ∧ (S*257=2^a+1) ∧ (S*2^18*(∏p∈R,(p+1))=2^(a+1)*3^6*(∏p∈R,p)) ∧ ((∑p∈R,(p+1).factorization 3)≤6))) :
    (fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) R≤187353/131072 := by
  have pos : 0<∏p∈R,p := prod_pos fun p hp => (h.1 p hp).1.pos
  have Spos : 0<S := by have := h.2.2.2.1; by_contra! bad; simp_all
  have b := h.2.2.2.2.1
  have src := h.2.2.2.1
  change S*262144*(∏p∈R,(p+1))=2^(a+1)*729*(∏p∈R,p) at b
  rw [pow_succ] at b
  have bound : 131072*(∏p∈R,(p+1))≤187353*(∏p∈R,p) := by
    by_contra! bad
    have strict := Nat.mul_lt_mul_of_pos_left bad Spos
    have eq : (S*257)*729*(∏p∈R,p)=(2^a+1)*729*(∏p∈R,p) := by rw [src]
    nlinarith only [b,strict,eq,pos]
  dsimp only
  rw [prod_div_distrib,div_le_div_iff₀ (prod_pos fun p hp => by exact_mod_cast (h.1 p hp).1.pos) (by norm_num)]
  have casted := Nat.cast_le (α:=ℚ).mpr bound
  push_cast at casted
  simpa [mul_comm] using casted


set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem piece_exists {a S C : ℕ} {R : Finset ℕ} (h : ((∀p∈R,p.Prime ∧ p≠2 ∧ p≠3) ∧ (Disjoint R ({3,7,11,17,43,67,83,257,331,661} : Finset ℕ)) ∧ (5∈R) ∧ (S*257=2^a+1) ∧ (S*2^18*(∏p∈R,(p+1))=2^(a+1)*3^6*(∏p∈R,p)) ∧ ((∑p∈R,(p+1).factorization 3)≤6))) (dv : C∣S) :
    ∃T,((T⊆R) ∧ (∀q∈R,q∣S → (q∈T ↔ q∣C)) ∧ (∀q∈R,∀r∈R,q∣r+1 → (q∈T ↔ r∈T)) ∧ (∀q∈T,q∣C ∨ ∃r∈T,q∣r+1)) := by
  obtain ⟨_,_,unique,separate,_,_,_⟩ := forest_rules h
  obtain ⟨T,sub,rt,edge,_,up⟩ := component_set (P:=R) (D:=1) dv unique separate
    (fun q hq d => False.elim ((h.1 q hq).1.not_dvd_one d))
    (fun q hq d => False.elim ((h.1 q hq).1.not_dvd_one d))
  exact ⟨T,sub,rt,edge,up⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem piece_apart {a S C D : ℕ} {R T U : Finset ℕ} (h : ((∀p∈R,p.Prime ∧ p≠2 ∧ p≠3) ∧ (Disjoint R ({3,7,11,17,43,67,83,257,331,661} : Finset ℕ)) ∧ (5∈R) ∧ (S*257=2^a+1) ∧ (S*2^18*(∏p∈R,(p+1))=2^(a+1)*3^6*(∏p∈R,p)) ∧ ((∑p∈R,(p+1).factorization 3)≤6)))
    (ct : ((T⊆R) ∧ (∀q∈R,q∣S → (q∈T ↔ q∣C)) ∧ (∀q∈R,∀r∈R,q∣r+1 → (q∈T ↔ r∈T)) ∧ (∀q∈T,q∣C ∨ ∃r∈T,q∣r+1))) (du : ((U⊆R) ∧ (∀q∈R,q∣S → (q∈U ↔ q∣D)) ∧ (∀q∈R,∀r∈R,q∣r+1 → (q∈U ↔ r∈U)) ∧ (∀q∈U,q∣D ∨ ∃r∈U,q∣r+1))) (both : C*D∣S) : Disjoint T U := by
  obtain ⟨_,_,un,_,square,_,_⟩ := forest_rules h
  exact EvenLayer.component_disjoint (fun q hq => ⟨(h.1 q hq).1,(h.1 q hq).2.1⟩)
    ct.1 du.1 ((dvd_mul_right C D).trans both) ((dvd_mul_left D C).trans both) both square un
    ct.2.1 du.2.1 ct.2.2.2 du.2.2.2

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem piece_cover {a S C D : ℕ} {R T U : Finset ℕ} (h : ((∀p∈R,p.Prime ∧ p≠2 ∧ p≠3) ∧ (Disjoint R ({3,7,11,17,43,67,83,257,331,661} : Finset ℕ)) ∧ (5∈R) ∧ (S*257=2^a+1) ∧ (S*2^18*(∏p∈R,(p+1))=2^(a+1)*3^6*(∏p∈R,p)) ∧ ((∑p∈R,(p+1).factorization 3)≤6)))
    (ct : ((T⊆R) ∧ (∀q∈R,q∣S → (q∈T ↔ q∣C)) ∧ (∀q∈R,∀r∈R,q∣r+1 → (q∈T ↔ r∈T)) ∧ (∀q∈T,q∣C ∨ ∃r∈T,q∣r+1))) (du : ((U⊆R) ∧ (∀q∈R,q∣S → (q∈U ↔ q∣D)) ∧ (∀q∈R,∀r∈R,q∣r+1 → (q∈U ↔ r∈U)) ∧ (∀q∈U,q∣D ∨ ∃r∈U,q∣r+1))) (both : C*D=S) : T∪U=R := by
  classical
  apply subset_antisymm (union_subset ct.1 du.1)
  intro p hp
  by_contra missing
  let V := R \ (T∪U)
  have ne : V.Nonempty := ⟨p,mem_sdiff.mpr ⟨hp,missing⟩⟩
  let q := V.max' ne
  obtain ⟨qr,out⟩ := mem_sdiff.mp (show q∈V from V.max'_mem ne)
  rcases (forest_rules h).2.2.2.2.2.2 q qr with root|⟨r,hr,edge⟩
  · have qd : q∣C*D := both ▸ root
    exact out ((h.1 q qr).1.dvd_mul.mp qd |>.elim
      (fun d => mem_union_left _ ((ct.2.1 q qr root).mpr d))
      (fun d => mem_union_right _ ((du.2.1 q qr root).mpr d)))
  · have rv : r∈V := mem_sdiff.mpr ⟨hr,fun rin => out ((mem_union.mp rin).elim
        (fun ht => mem_union_left _ ((ct.2.2.1 q qr r hr edge).mpr ht))
        (fun hu => mem_union_right _ ((du.2.2.1 q qr r hr edge).mpr hu)))⟩
    have large := V.le_max' r rv
    have inc := two_mul_le (h.1 q qr).1 (h.1 q qr).2.1 (h.1 r hr).1 (h.1 r hr).2.1 edge
    have qp := (h.1 q qr).1.two_le
    omega

end ElevenEight

namespace ElevenEight
open Finset
open BinarySourceComponent

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem piece_numeric {a S C : ℕ} {R T : Finset ℕ} (h : ((∀p∈R,p.Prime ∧ p≠2 ∧ p≠3) ∧ (Disjoint R ({3,7,11,17,43,67,83,257,331,661} : Finset ℕ)) ∧ (5∈R) ∧ (S*257=2^a+1) ∧ (S*2^18*(∏p∈R,(p+1))=2^(a+1)*3^6*(∏p∈R,p)) ∧ ((∑p∈R,(p+1).factorization 3)≤6)))
    (ct : ((T⊆R) ∧ (∀q∈R,q∣S → (q∈T ↔ q∣C)) ∧ (∀q∈R,∀r∈R,q∣r+1 → (q∈T ↔ r∈T)) ∧ (∀q∈T,q∣C ∨ ∃r∈T,q∣r+1))) (cs : C∣S) (no3 : ¬3∣S) :
    ∃t,(fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) T*(C:ℚ)=(3:ℚ)^((fun T : Finset ℕ => ∑p∈T,(p+1).factorization 3) T)*2^t := by
  classical
  obtain ⟨root,child,_,_,_,_,_⟩ := forest_rules h
  have sPos : 0<S := by have := h.2.2.2.1; by_contra! bad; simp_all
  have cPos : 0<C := Nat.pos_of_dvd_of_pos cs sPos
  let X := C*∏p∈T,(p+1)
  have xp : 0<X := Nat.mul_pos cPos (prod_pos fun p _ => Nat.succ_pos p)
  have simple (p : ℕ) (hp : p∈T) : ¬p^2∣X := by
    intro sq
    have all : X∣S*2^18*(∏p∈R,(p+1)) :=
      mul_dvd_mul (cs.mul_right _) (prod_dvd_prod_of_subset _ _ _ ct.1)
    exact no_square h (ct.1 hp) ((show p*p∣X by simpa [pow_two] using sq).trans all)
  have supp (p : ℕ) (pr : p.Prime) (n2 : p≠2) (n3 : p≠3) : p∣X ↔ p∈T :=
    component_primes cs ct.1 root (fun q qp q2 q3 r hr => child r hr q qp q2 q3) ct.2.1 ct.2.2.1 ct.2.2.2 pr n2 n3
  have fac := EightSharedFactors.component_factor_all xp.ne' (fun p hp => h.1 p (ct.1 hp)) supp simple
  have three : X.factorization 3=(fun T : Finset ℕ => ∑p∈T,(p+1).factorization 3) T := by
    change (C*∏p∈T,(p+1)).factorization 3=_
    rw [Nat.factorization_mul cPos.ne' (prod_ne_zero_iff.mpr fun p _ => Nat.succ_ne_zero p),
      Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd (fun cd => no3 (cd.trans cs)),zero_add]
    exact Nat.factorization_prod_apply fun p _ => Nat.succ_ne_zero p
  rw [three] at fac
  have raw : (C:ℚ)*(∏p∈T,((p:ℚ)+1))=(2:ℚ)^X.factorization 2*3^((fun T : Finset ℕ => ∑p∈T,(p+1).factorization 3) T)*(∏p∈T,(p:ℚ)) := by
    have casted := congrArg (fun y : ℕ => (y:ℚ))
      (show C*(∏p∈T,(p+1))=2^X.factorization 2*3^((fun T : Finset ℕ => ∑p∈T,(p+1).factorization 3) T)*(∏p∈T,p) from fac)
    simpa only [Nat.cast_mul,Nat.cast_prod,Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat] using casted
  have nz : (∏p∈T,(p:ℚ))≠0 := prod_ne_zero_iff.mpr fun p hp => by exact_mod_cast (h.1 p (ct.1 hp)).1.ne_zero
  refine ⟨X.factorization 2,?_⟩
  dsimp only
  rw [prod_div_distrib,div_mul_eq_mul_div,div_eq_iff nz]
  linarith only [raw]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem piece_properties {a S C : ℕ} {R T : Finset ℕ} (h : ((∀p∈R,p.Prime ∧ p≠2 ∧ p≠3) ∧ (Disjoint R ({3,7,11,17,43,67,83,257,331,661} : Finset ℕ)) ∧ (5∈R) ∧ (S*257=2^a+1) ∧ (S*2^18*(∏p∈R,(p+1))=2^(a+1)*3^6*(∏p∈R,p)) ∧ ((∑p∈R,(p+1).factorization 3)≤6))) (ct : ((T⊆R) ∧ (∀q∈R,q∣S → (q∈T ↔ q∣C)) ∧ (∀q∈R,∀r∈R,q∣r+1 → (q∈T ↔ r∈T)) ∧ (∀q∈T,q∣C ∨ ∃r∈T,q∣r+1))) :
    (∀p∈T,p.Prime ∧ p≠2 ∧ p≠3) ∧
    (∀p∈T,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈T) ∧
    (∀q∈T,∀r∈T,∀p∈T,q∣r+1 → q∣p+1 → r=p) ∧
    (∀p∈T,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧
    1≤(fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) T ∧ (fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) T≤187353/131072 ∧ (fun T : Finset ℕ => ∑p∈T,(p+1).factorization 3) T≤6 := by
  obtain ⟨_,child,unique,_,_,square,_⟩ := forest_rules h
  refine ⟨fun p hp => h.1 p (ct.1 hp),?_,?_,?_,?_,?_,?_⟩
  · intro p hp q qp n2 n3 d
    have qr:=child p (ct.1 hp) q qp n2 n3 d
    exact (ct.2.2.1 q qr p (ct.1 hp) d).mpr hp
  · exact fun q hq r hr p hp => unique q (ct.1 hq) r (ct.1 hr) p (ct.1 hp)
  · exact fun p hp => square p (ct.1 hp)
  · have := amount_mono (empty_subset T) (fun p hp => (h.1 p (ct.1 hp)).1.pos)
    simpa using this
  · exact (amount_mono ct.1 (fun p hp => (h.1 p hp).1.pos)).trans (amount_whole h)
  · exact (sum_le_sum_of_subset_of_nonneg ct.1 (fun p _ _ => Nat.zero_le ((p+1).factorization 3))).trans h.2.2.2.2.2

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- An uncharged geometric component contains the Mersenne prime dictated by its base. -/
theorem free_mersenne {a S C b u : ℕ} {R T : Finset ℕ} (h : ((∀p∈R,p.Prime ∧ p≠2 ∧ p≠3) ∧ (Disjoint R ({3,7,11,17,43,67,83,257,331,661} : Finset ℕ)) ∧ (5∈R) ∧ (S*257=2^a+1) ∧ (S*2^18*(∏p∈R,(p+1))=2^(a+1)*3^6*(∏p∈R,p)) ∧ ((∑p∈R,(p+1).factorization 3)≤6))) (ct : ((T⊆R) ∧ (∀q∈R,q∣S → (q∈T ↔ q∣C)) ∧ (∀q∈R,∀r∈R,q∣r+1 → (q∈T ↔ r∈T)) ∧ (∀q∈T,q∣C ∨ ∃r∈T,q∣r+1)))
    (cs : C∣S) (no3 : ¬3∣S) (even : Even b) (big : 8≤b) (hU : 2≤u)
    (geom : C*(2^b+1)=2^(b*u)+1) (zero : (fun T : Finset ℕ => ∑p∈T,(p+1).factorization 3) T=0) :
    2^(b+1)-1∈T := by
  classical
  obtain ⟨t,val⟩ := piece_numeric h ct cs no3
  obtain ⟨ord,close,unique,_,lo,hi,_⟩:=piece_properties h ct
  rw [zero,pow_zero,one_mul] at val
  have sPos : 0<S := by have := h.2.2.2.1; by_contra! bad; simp_all
  have cPos := Nat.pos_of_dvd_of_pos cs sPos
  have cr : 0<(C:ℚ) := by exact_mod_cast cPos
  have div : (fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) T=(2:ℚ)^t/C := (eq_div_iff cr.ne').mpr val
  have low : C≤2^t := by
    rw [div] at lo
    exact_mod_cast (by simpa using (le_div_iff₀ cr).mp lo : (C:ℚ) ≤ 2^t)
  have high : 2^t≤2*C := by
    have upper : (fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) T≤2 := hi.trans (by norm_num)
    rw [div] at upper
    exact_mod_cast (div_le_iff₀ cr).mp upper
  apply ForestMersenneTail.forced_even_forest even (by omega) hU T (fun p hp => ⟨(ord p hp).1,(ord p hp).2.1⟩) _ unique
  · rw [←EvenLayer.dyadic_value (by omega : 1≤b) hU geom low high,←div]
    apply prod_congr rfl
    intro p hp
    have nz : (p:ℚ)≠0 := by exact_mod_cast (ord p hp).1.ne_zero
    rw [add_div,div_self nz]
  · intro p hp q qp n2 d
    by_cases n3 : q=3
    · subst q
      have cost : 0<(p+1).factorization 3 := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero p) d
      have one := Finset.single_le_sum (f:=fun x : ℕ => (x+1).factorization 3)
        (fun x _ => Nat.zero_le _) hp
      change (p+1).factorization 3≤(fun T : Finset ℕ => ∑p∈T,(p+1).factorization 3) T at one
      rw [zero] at one
      exact False.elim ((Nat.not_le_of_lt cost) one)
    · exact close p hp q qp n2 n3 d

end ElevenEight


namespace ElevenEight

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- The quotient of two consecutive levels of the even exponent tower is between
256/257 and 1 times its binary scale. -/
theorem quotient_scale {b u C : ℕ} (hb : 8 ≤ b) (hu : 2 ≤ u)
    (shape : C * (2^b + 1) = 2^(b*u) + 1) :
    256*2^(b*(u-1)) ≤ 257*C ∧ C ≤ 2^(b*(u-1)) := by
  let B := (2:ℕ)^b
  let Y := (2:ℕ)^(b*(u-1))
  have Bbig : 256 ≤ B := (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hb)
  have Ypos : 1 ≤ Y := Nat.one_le_pow _ _ (by decide)
  have deg : b*u = b + b*(u-1) := by
    obtain ⟨v,hv⟩ := Nat.exists_eq_succ_of_ne_zero (show u≠0 by omega)
    rw [hv,Nat.succ_sub_one,Nat.mul_succ,Nat.add_comm]
  have eq : C*(B+1) = B*Y+1 := by simpa only [B,Y,deg,pow_add] using shape
  change 256*Y ≤ 257*C ∧ C≤Y
  have small : C≤Y := by
    by_contra! bad
    have more := Nat.mul_le_mul_right (B+1) (show Y+1≤C by omega)
    nlinarith only [eq,more,Bbig,Ypos]
  have diff : C + (Y-C)=Y := Nat.add_sub_of_le small
  have enough := Nat.mul_le_mul_right (Y-C) Bbig
  constructor
  · nlinarith only [eq,diff,congrArg (fun z : ℕ => B*z) diff,enough]
  · exact small

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem gap {x : ℚ} {m t d : ℕ} (j : ℕ)
    (lo : 256/257≤x) (hi : x≤187353/131072) (eq : x*2^d=(m:ℚ)*2^t)
    (lower : (m:ℚ)<(256/257)*2^(j+1)) (upper : (187353/131072:ℚ)*2^j<(m:ℚ)) : False := by
  have tp : (0:ℚ)<2^t := by positivity
  rcases le_or_gt d (t+j) with down|up
  · have pow := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) down
    rw [pow_add] at pow
    have comp := mul_le_mul hi pow (by positivity : (0:ℚ)≤2^d) (by norm_num : (0:ℚ)≤187353/131072)
    have strict := mul_lt_mul_of_pos_right upper tp
    nlinarith only [eq,comp,strict]
  · have index : t+(j+1)≤d := by omega
    have pow := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) index
    rw [pow_add] at pow
    have comp := mul_le_mul lo pow (by positivity : (0:ℚ)≤2^t*2^(j+1)) (lo.trans' (by norm_num))
    have strict := mul_lt_mul_of_pos_right lower tp
    nlinarith only [eq,comp,strict]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem pin {x : ℚ} {m t d : ℕ} (j : ℕ)
    (lo : 256/257≤x) (hi : x≤187353/131072) (eq : x*2^d=(m:ℚ)*2^t)
    (lower : (m:ℚ)<(256/257)*2^(j+2)) (upper : (187353/131072:ℚ)*2^j<(m:ℚ)) :
    d=t+(j+1) := by
  have tp : (0:ℚ)<2^t := by positivity
  have left : ¬d≤t+j := by
    intro down
    have pow := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) down
    rw [pow_add] at pow
    have comp := mul_le_mul hi pow (by positivity : (0:ℚ)≤2^d) (by norm_num : (0:ℚ)≤187353/131072)
    have strict := mul_lt_mul_of_pos_right upper tp
    nlinarith only [eq,comp,strict]
  have right : ¬t+(j+2)≤d := by
    intro up
    have pow := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) up
    rw [pow_add] at pow
    have comp := mul_le_mul lo pow (by positivity : (0:ℚ)≤2^t*2^(j+2)) (lo.trans' (by norm_num))
    have strict := mul_lt_mul_of_pos_right lower tp
    nlinarith only [eq,comp,strict]
  omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- Below the total residual abundance only even ternary valuations fit between
consecutive powers of two. A two-unit component cannot contain the prime five. -/
theorem charge_cases {C b u t v : ℕ} {A : ℚ} (hb : 8≤b) (hu : 2≤u)
    (shape : C*(2^b+1)=2^(b*u)+1) (lo : 1≤A) (hi : A≤187353/131072) (cost : v≤6)
    (value : A*(C:ℚ)=(3:ℚ)^v*2^t) :
    (v=0 ∨ v=2 ∨ v=4 ∨ v=6) ∧ (v=2 → A≤2313/2048) ∧
      (v=2 → A*(C:ℚ)=(9/8)*(2:ℚ)^(b*(u-1))) ∧
      (v=4 → A*(C:ℚ)=(81/64)*(2:ℚ)^(b*(u-1))) := by
  let d := b*(u-1)
  let x := A*(C:ℚ)/(2:ℚ)^d
  have dp : (0:ℚ)<2^d := by positivity
  obtain ⟨near,below⟩ := quotient_scale hb hu shape
  have nearQ : 256*(2:ℚ)^d≤257*(C:ℚ) := by exact_mod_cast near
  have belowQ : (C:ℚ)≤(2:ℚ)^d := by exact_mod_cast below
  have atLeast := mul_le_mul_of_nonneg_right lo (by positivity : (0:ℚ)≤C)
  have atMost := mul_le_mul hi belowQ (by positivity : (0:ℚ)≤C) (by norm_num : (0:ℚ)≤187353/131072)
  have lowX : 256/257≤x := by apply (le_div_iff₀ dp).2; nlinarith only [nearQ,atLeast]
  have highX : x≤187353/131072 := (div_le_iff₀ dp).2 atMost
  have balance : x*2^d=(3:ℚ)^v*2^t := by simpa [x,ne_of_gt dp] using value
  have alternatives : v=0 ∨ v=2 ∨ v=4 ∨ v=6 := by
    interval_cases v
    · omega
    · exact False.elim (gap (m:=3) 1 lowX highX (by simpa using balance) (by norm_num) (by norm_num))
    · omega
    · exact False.elim (gap (m:=27) 4 lowX highX (by norm_num at balance ⊢; exact balance) (by norm_num) (by norm_num))
    · omega
    · exact False.elim (gap (m:=243) 7 lowX highX (by norm_num at balance ⊢; exact balance) (by norm_num) (by norm_num))
    · omega
  have two (h : v=2) : A*(C:ℚ)=(9/8)*(2:ℚ)^d := by
    have eq : x*2^d=(9:ℚ)*2^t := by rw [h] at balance; norm_num at balance; exact balance
    have deg := pin (m:=9) 2 lowX highX eq (by norm_num) (by norm_num)
    rw [h] at value
    rw [deg,pow_add]
    norm_num at value ⊢
    linarith only [value]
  refine ⟨alternatives,?_,two,?_⟩
  · intro h2
    have eq := two h2
    have mul := mul_le_mul_of_nonneg_left nearQ (show 0≤A by linarith)
    have bound : A*(2:ℚ)^d≤(2313/2048)*2^d := by nlinarith only [mul,eq]
    exact (mul_le_mul_iff_of_pos_right dp).mp bound
  · intro h4
    have eq : x*2^d=(81:ℚ)*2^t := by rw [h4] at balance; norm_num at balance; exact balance
    have deg := pin (m:=81) 5 lowX highX eq (by norm_num) (by norm_num)
    change A*(C:ℚ)=(81/64)*(2:ℚ)^d
    rw [h4] at value
    rw [deg,pow_add]
    norm_num at value ⊢
    linarith only [value]

end ElevenEight


namespace ElevenEight

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem scaled_value {A r : ℚ} {b u C : ℕ} (hu : 2≤u)
    (shape : C*(2^b+1)=2^(b*u)+1) (value : A*(C:ℚ)=r*(2:ℚ)^(b*(u-1))) :
    A*(1+1/(2:ℚ)^(b*u)) = r*(1+1/(2:ℚ)^b) := by
  let B := (2:ℚ)^b
  let Y := (2:ℚ)^(b*(u-1))
  have bp : 0<B := by dsimp [B]; positivity
  have yp : 0<Y := by dsimp [Y]; positivity
  have split : b*u=b+b*(u-1) := by
    obtain ⟨z,hz⟩:=Nat.exists_eq_succ_of_ne_zero (show u≠0 by omega)
    rw [hz,Nat.succ_sub_one,Nat.mul_succ,Nat.add_comm]
  have eq : (2:ℚ)^(b*u)=B*Y := by rw [split,pow_add]
  have formula : (C:ℚ)*(B+1)=B*Y+1 := by
    rw [←eq]
    dsimp only [B]
    exact_mod_cast shape
  have val : A*(C:ℚ)=r*Y := value
  have raw : A*(B*Y+1)=r*Y*(B+1) := by rw [←formula,←val]; ring
  rw [eq]
  change A*(1+1/(B*Y))=r*(1+1/B)
  field_simp [bp.ne',yp.ne']
  linear_combination raw

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem small_error {A : ℚ} {j : ℕ} (small : A≤2) (big : 51≤j) :
    A*(1/(2:ℚ)^j)≤1/(2:ℚ)^50 := by
  have high : (2:ℚ)^51≤2^j := pow_le_pow_right₀ (by norm_num) big
  have dp : (0:ℚ)<2^j := by positivity
  rw [mul_one_div,div_le_div_iff₀ dp (by positivity)]
  norm_num at high ⊢
  linarith only [small,high]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem first_two_window {A : ℚ} {u C : ℕ} (hu : 7≤u) (lo : 1≤A) (hi : A≤2)
    (shape : C*(2^8+1)=2^(8*u)+1) (value : A*(C:ℚ)=(9/8)*(2:ℚ)^(8*(u-1))) :
    (2313/2048-1/(2:ℚ)^50)≤A ∧ A≤2313/2048+1/(2:ℚ)^50 := by
  have law := scaled_value (by omega : 2≤u) shape value
  have small := small_error hi (by omega : 51≤8*u)
  have pos : 0≤A*(1/(2:ℚ)^(8*u)) := mul_nonneg (zero_le_one.trans lo) (by positivity)
  norm_num only [show (2:ℚ)^8=256 by norm_num] at law
  constructor <;> nlinarith only [law,small,pos]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem later_window {A r : ℚ} {b u C : ℕ} (hb : 51≤b) (hu : 2≤u) (lo : 1≤A) (hi : A≤2)
    (rl : 0≤r) (rh : r≤2) (shape : C*(2^b+1)=2^(b*u)+1) (value : A*(C:ℚ)=r*(2:ℚ)^(b*(u-1))) :
    r-1/(2:ℚ)^50≤A ∧ A≤r+1/(2:ℚ)^50 := by
  have law := scaled_value hu shape value
  have bu := hb.trans (Nat.le_mul_of_pos_right b (by omega : 0<u))
  have lsmall := small_error hi bu
  have rsmall := small_error rh hb
  have lp : 0≤A*(1/(2:ℚ)^(b*u)) := mul_nonneg (zero_le_one.trans lo) (by positivity)
  have rp : 0≤r*(1/(2:ℚ)^b) := mul_nonneg rl (by positivity)
  constructor <;> nlinarith only [law,lsmall,rsmall,lp,rp]

end ElevenEight

namespace ElevenEightFirstNumeric
open Finset E5RemainderLeaves



set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem low_node {Q K D : Finset ℕ} {v : ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤v) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (2313/2048-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤2313/2048+1/(2:ℚ)^50)))
    (sub : K⊆Q) (ban : Disjoint Q D)
    (J R factors : Finset ℕ) (t g z : ℕ) (f : ℕ→ℕ)
    (root : (fun K : Finset ℕ => K.filter (fun q => ∀p∈K,¬q∣p+1)) K=R)
    (cost : (∑p∈K,(p+1).factorization 3)+t=v)
    (jpos : ∀p∈J,2≤p) (sz : ∀q∈R,2≤f q ∧ f q≤2^30) (gs : 2≤g ∧ g≤2^30)
    (ms : ∀p∈({3,7,31,127,8191,131071,524287}:Finset ℕ),p∈K ∨ p∈D ∨ p∈J ∨ (2313/2048+1/(2:ℚ)^50)<(fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) K*(((p:ℚ)+1)/p))
    (zp : 0<z) (cut : (2313/2048+1/(2:ℚ)^50)<(fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) K*(((z:ℚ)+1)/z))
    (cert : ∀W∈R.powerset,∀c : Fin (t+1),∀e : Fin 32,
      let p:=2^e.val*3^c.val*(∏q∈W,q)-1
      (if wn : W.Nonempty then f (W.min' wn) else g)≤p ∨ (W=∅ ∧ c.val=0) ∨
      p∈K ∨ p∈D ∨ (0<p ∧ p≤z) ∨ ∃d∈factors,1<d ∧ d<p ∧ d∣p)
    (gap : (fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) K*(((∏q∈R,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) (f q))*(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) g^t)*((∏p∈J,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p)*(536870912/536870908)))<(2313/2048-1/(2:ℚ)^50)) :
    False := by
  have budget : (∑p∈Q\K,(p+1).factorization 3)≤t := by
    have dif : (∑p∈Q\K,(p+1).factorization 3)+(∑p∈K,(p+1).factorization 3)=∑p∈Q,(p+1).factorization 3 :=
      sum_sdiff sub
    have total := h.2.1
    omega
  have s : ∀q∈(fun K : Finset ℕ => K.filter (fun q => ∀p∈K,¬q∣p+1)) K,2≤f q ∧ f q≤2^30 := root ▸ sz
  have ready := E5RemainderLeaves.multi_upper (K:=K) (D:=D) (J:=J) (hi:=(2313/2048+1/(2:ℚ)^50)) (t:=t) (g:=g)
    f sub ban h.1 budget h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.2 jpos s gs ms (by
      rw [root]
      intro W hw c e
      let p := 2^e.val*3^c.val*(∏q∈W,q)-1
      rcases cert W hw c e with a|a|a|a|a|⟨d,_,above,below,dvd⟩
      · exact Or.inl a
      · exact Or.inr (Or.inl a)
      · exact Or.inr (Or.inr (Or.inl a))
      · exact Or.inr (Or.inr (Or.inr (Or.inl a)))
      · apply Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (cut.trans_le ?_)))))
        apply mul_le_mul_of_nonneg_left _ (prod_nonneg (fun x _ => by positivity))
        have hz : (0:ℚ)<z := by exact_mod_cast zp
        have hp : (0:ℚ)<p := by exact_mod_cast a.1
        apply (div_le_div_iff₀ hz hp).2
        have q : (p:ℚ)≤z := by exact_mod_cast a.2
        change ((z:ℚ)+1)*p≤((p:ℚ)+1)*z
        nlinarith only [q]
      · apply Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))
        intro hp
        rcases (Nat.dvd_prime hp).mp dvd with d1|de <;> omega)
  rw [root] at ready
  exact (not_lt_of_ge h.2.2.2.2.2.1) (ready.trans_lt gap)

end ElevenEightFirstNumeric
namespace ElevenEightFirstNeeds23
open Finset E5RemainderLeaves ElevenEightFirstNumeric

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n7 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤2) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (2313/2048-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤2313/2048+1/(2:ℚ)^50))) (inc : ({31} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,11,17,23,43,47,61,67,83,257,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({31} : Finset ℕ) ({2,5} : Finset ℕ)
    2 71 10 (fun q : ℕ => if q=31 then 114 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n4 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤2) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (2313/2048-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤2313/2048+1/(2:ℚ)^50))) (inc : ({31,61} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,11,17,23,43,47,67,83,257,331,661} : Finset ℕ)) : False := by
  have n5 (inc : ({31,61,71} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,23,43,47,67,83,257,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({61,71} : Finset ℕ) ({2} : Finset ℕ)
      0 2 16 (fun q : ℕ => if q=61 then 92 else if q=71 then 92 else 2)
    all_goals decide +kernel
  have n6 (inc : ({31,61} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,23,43,47,67,71,83,257,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({61} : Finset ℕ) ({2,5} : Finset ℕ)
      2 105 13 (fun q : ℕ => if q=61 then 105 else 2)
    all_goals decide +kernel
  by_cases hQ : 71∈Q
  · apply n5 ?_ ban
    rw [show ({31,61,71} : Finset ℕ)=insert 71 ({31,61} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n6 inc
    rw [show ({3,5,7,11,17,23,43,47,67,71,83,257,331,661} : Finset ℕ)=insert 71 ({3,5,7,11,17,23,43,47,67,83,257,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n0 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤2) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (2313/2048-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤2313/2048+1/(2:ℚ)^50))) (inc : (∅ : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,11,17,23,43,67,83,257,331,661} : Finset ℕ)) : False := by
  have n2 (inc : ({31,47} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,23,43,67,83,257,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({31,47} : Finset ℕ) ({2,3,5,11} : Finset ℕ)
      1 191 14 (fun q : ℕ => if q=31 then 61 else if q=47 then 209 else 2)
    all_goals decide +kernel
  have n3 (inc : ({31} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,23,43,47,67,83,257,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 61∈Q
    · apply n4 h ?_ ban
      rw [show ({31,61} : Finset ℕ)=insert 61 ({31} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n7 h inc
      rw [show ({3,5,7,11,17,23,43,47,61,67,83,257,331,661} : Finset ℕ)=insert 61 ({3,5,7,11,17,23,43,47,67,83,257,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n1 (inc : ({31} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,23,43,67,83,257,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 47∈Q
    · apply n2 ?_ ban
      rw [show ({31,47} : Finset ℕ)=insert 47 ({31} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n3 inc
      rw [show ({3,5,7,11,17,23,43,47,67,83,257,331,661} : Finset ℕ)=insert 47 ({3,5,7,11,17,23,43,67,83,257,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n8 (inc : (∅ : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,23,31,43,67,83,257,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) (∅ : Finset ℕ) ({2,5} : Finset ℕ)
      2 38 7 (fun q : ℕ => 2)
    all_goals decide +kernel
  by_cases hQ : 31∈Q
  · apply n1 ?_ ban
    rw [show ({31} : Finset ℕ)=insert 31 (∅ : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n8 inc
    rw [show ({3,5,7,11,17,23,31,43,67,83,257,331,661} : Finset ℕ)=insert 31 ({3,5,7,11,17,23,43,67,83,257,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem exclusion {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤2) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (2313/2048-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤2313/2048+1/(2:ℚ)^50)))
    (inc : (∅ : Finset ℕ)⊆Q) (ban : Disjoint Q ({3,5,7,11,17,23,43,67,83,257,331,661} : Finset ℕ)) : False := n0 h inc ban
end ElevenEightFirstNeeds23
namespace ElevenEightFirstNeeds31
open Finset E5RemainderLeaves ElevenEightFirstNumeric

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n0 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤2) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (2313/2048-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤2313/2048+1/(2:ℚ)^50))) (inc : (∅ : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,11,17,31,43,67,83,257,331,661} : Finset ℕ)) : False := by
  have n1 (inc : ({23} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,31,43,67,83,257,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({23} : Finset ℕ) ({2,3,7} : Finset ℕ)
      1 47 12 (fun q : ℕ => if q=23 then 98 else 2)
    all_goals decide +kernel
  have n2 (inc : (∅ : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,23,31,43,67,83,257,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) (∅ : Finset ℕ) ({2,5} : Finset ℕ)
      2 38 7 (fun q : ℕ => 2)
    all_goals decide +kernel
  by_cases hQ : 23∈Q
  · apply n1 ?_ ban
    rw [show ({23} : Finset ℕ)=insert 23 (∅ : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n2 inc
    rw [show ({3,5,7,11,17,23,31,43,67,83,257,331,661} : Finset ℕ)=insert 23 ({3,5,7,11,17,31,43,67,83,257,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem exclusion {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤2) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (2313/2048-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤2313/2048+1/(2:ℚ)^50)))
    (inc : (∅ : Finset ℕ)⊆Q) (ban : Disjoint Q ({3,5,7,11,17,31,43,67,83,257,331,661} : Finset ℕ)) : False := n0 h inc ban
end ElevenEightFirstNeeds31
namespace ElevenEightFirstNeeds47
open Finset E5RemainderLeaves ElevenEightFirstNumeric

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n15 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤2) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (2313/2048-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤2313/2048+1/(2:ℚ)^50))) (inc : ({31} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,11,17,23,43,47,61,67,83,257,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({31} : Finset ℕ) ({2,5} : Finset ℕ)
    2 71 10 (fun q : ℕ => if q=31 then 114 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n12 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤2) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (2313/2048-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤2313/2048+1/(2:ℚ)^50))) (inc : ({31,61} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,11,17,23,43,47,67,83,257,331,661} : Finset ℕ)) : False := by
  have n13 (inc : ({31,61,71} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,23,43,47,67,83,257,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({61,71} : Finset ℕ) ({2} : Finset ℕ)
      0 2 16 (fun q : ℕ => if q=61 then 92 else if q=71 then 92 else 2)
    all_goals decide +kernel
  have n14 (inc : ({31,61} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,23,43,47,67,71,83,257,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({61} : Finset ℕ) ({2,5} : Finset ℕ)
      2 105 13 (fun q : ℕ => if q=61 then 105 else 2)
    all_goals decide +kernel
  by_cases hQ : 71∈Q
  · apply n13 ?_ ban
    rw [show ({31,61,71} : Finset ℕ)=insert 71 ({31,61} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n14 inc
    rw [show ({3,5,7,11,17,23,43,47,67,71,83,257,331,661} : Finset ℕ)=insert 71 ({3,5,7,11,17,23,43,47,67,83,257,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n8 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤2) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (2313/2048-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤2313/2048+1/(2:ℚ)^50))) (inc : ({23,31} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,11,17,43,47,61,67,83,257,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({23,31} : Finset ℕ) ({2,3,5,7,13} : Finset ℕ)
    1 191 20 (fun q : ℕ => if q=23 then 137 else if q=31 then 318 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n3 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤2) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (2313/2048-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤2313/2048+1/(2:ℚ)^50))) (inc : ({23,31,61} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,11,17,43,47,67,83,257,331,661} : Finset ℕ)) : False := by
  have n5 (inc : ({23,31,61,127,137} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,47,67,83,257,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({61,127,137} : Finset ℕ) ({2,3,11} : Finset ℕ)
      0 2 62 (fun q : ℕ => if q=61 then 382 else if q=127 then 382 else if q=137 then 382 else 2)
    all_goals decide +kernel
  have n6 (inc : ({23,31,61,127} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,47,67,83,137,257,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({23,61,127} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
      1 191 42 (fun q : ℕ => if q=23 then 367 else if q=61 then 487 else if q=127 then 672 else 2)
    all_goals decide +kernel
  have n4 (inc : ({23,31,61,127} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,47,67,83,257,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 137∈Q
    · apply n5 ?_ ban
      rw [show ({23,31,61,127,137} : Finset ℕ)=insert 137 ({23,31,61,127} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n6 inc
      rw [show ({3,5,7,11,17,43,47,67,83,137,257,331,661} : Finset ℕ)=insert 137 ({3,5,7,11,17,43,47,67,83,257,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n7 (inc : ({23,31,61} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,47,67,83,127,257,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({23,61} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
      1 191 31 (fun q : ℕ => if q=23 then 137 else if q=61 then 347 else 2)
    all_goals decide +kernel
  by_cases hQ : 127∈Q
  · apply n4 ?_ ban
    rw [show ({23,31,61,127} : Finset ℕ)=insert 127 ({23,31,61} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n7 inc
    rw [show ({3,5,7,11,17,43,47,67,83,127,257,331,661} : Finset ℕ)=insert 127 ({3,5,7,11,17,43,47,67,83,257,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n0 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤2) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (2313/2048-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤2313/2048+1/(2:ℚ)^50))) (inc : (∅ : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,11,17,43,47,67,83,257,331,661} : Finset ℕ)) : False := by
  have n2 (inc : ({23,31} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,47,67,83,257,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 61∈Q
    · apply n3 h ?_ ban
      rw [show ({23,31,61} : Finset ℕ)=insert 61 ({23,31} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n8 h inc
      rw [show ({3,5,7,11,17,43,47,61,67,83,257,331,661} : Finset ℕ)=insert 61 ({3,5,7,11,17,43,47,67,83,257,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n9 (inc : ({23} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,31,43,47,67,83,257,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({23} : Finset ℕ) ({2,3} : Finset ℕ)
      1 64 12 (fun q : ℕ => if q=23 then 64 else 2)
    all_goals decide +kernel
  have n1 (inc : ({23} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,47,67,83,257,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 31∈Q
    · apply n2 ?_ ban
      rw [show ({23,31} : Finset ℕ)=insert 31 ({23} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n9 inc
      rw [show ({3,5,7,11,17,31,43,47,67,83,257,331,661} : Finset ℕ)=insert 31 ({3,5,7,11,17,43,47,67,83,257,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n11 (inc : ({31} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,23,43,47,67,83,257,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 61∈Q
    · apply n12 h ?_ ban
      rw [show ({31,61} : Finset ℕ)=insert 61 ({31} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n15 h inc
      rw [show ({3,5,7,11,17,23,43,47,61,67,83,257,331,661} : Finset ℕ)=insert 61 ({3,5,7,11,17,23,43,47,67,83,257,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n16 (inc : (∅ : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,23,31,43,47,67,83,257,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) (∅ : Finset ℕ) ({2,5} : Finset ℕ)
      2 38 7 (fun q : ℕ => 2)
    all_goals decide +kernel
  have n10 (inc : (∅ : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,23,43,47,67,83,257,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 31∈Q
    · apply n11 ?_ ban
      rw [show ({31} : Finset ℕ)=insert 31 (∅ : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n16 inc
      rw [show ({3,5,7,11,17,23,31,43,47,67,83,257,331,661} : Finset ℕ)=insert 31 ({3,5,7,11,17,23,43,47,67,83,257,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  by_cases hQ : 23∈Q
  · apply n1 ?_ ban
    rw [show ({23} : Finset ℕ)=insert 23 (∅ : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n10 inc
    rw [show ({3,5,7,11,17,23,43,47,67,83,257,331,661} : Finset ℕ)=insert 23 ({3,5,7,11,17,43,47,67,83,257,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem exclusion {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤2) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (2313/2048-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤2313/2048+1/(2:ℚ)^50)))
    (inc : (∅ : Finset ℕ)⊆Q) (ban : Disjoint Q ({3,5,7,11,17,43,47,67,83,257,331,661} : Finset ℕ)) : False := n0 h inc ban
end ElevenEightFirstNeeds47
namespace ElevenEightFirstNeeds8191
open Finset E5RemainderLeaves ElevenEightFirstNumeric

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n45 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤2) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (2313/2048-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤2313/2048+1/(2:ℚ)^50))) (inc : ({31} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,11,17,23,43,47,67,83,257,331,661,8191} : Finset ℕ)) : False := by
  have n47 (inc : ({31,61,71} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,23,43,47,67,83,257,331,661,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,131071,524287} : Finset ℕ) ({61,71} : Finset ℕ) ({2} : Finset ℕ)
      0 2 16 (fun q : ℕ => if q=61 then 92 else if q=71 then 92 else 2)
    all_goals decide +kernel
  have n48 (inc : ({31,61} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,23,43,47,67,71,83,257,331,661,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,131071,524287} : Finset ℕ) ({61} : Finset ℕ) ({2,5} : Finset ℕ)
      2 104 13 (fun q : ℕ => if q=61 then 104 else 2)
    all_goals decide +kernel
  have n46 (inc : ({31,61} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,23,43,47,67,83,257,331,661,8191} : Finset ℕ)) : False := by
    by_cases hQ : 71∈Q
    · apply n47 ?_ ban
      rw [show ({31,61,71} : Finset ℕ)=insert 71 ({31,61} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n48 inc
      rw [show ({3,5,7,11,17,23,43,47,67,71,83,257,331,661,8191} : Finset ℕ)=insert 71 ({3,5,7,11,17,23,43,47,67,83,257,331,661,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n49 (inc : ({31} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,23,43,47,61,67,83,257,331,661,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,131071,524287} : Finset ℕ) ({31} : Finset ℕ) ({2,5} : Finset ℕ)
      2 71 10 (fun q : ℕ => if q=31 then 113 else 2)
    all_goals decide +kernel
  by_cases hQ : 61∈Q
  · apply n46 ?_ ban
    rw [show ({31,61} : Finset ℕ)=insert 61 ({31} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n49 inc
    rw [show ({3,5,7,11,17,23,43,47,61,67,83,257,331,661,8191} : Finset ℕ)=insert 61 ({3,5,7,11,17,23,43,47,67,83,257,331,661,8191} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n44 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤2) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (2313/2048-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤2313/2048+1/(2:ℚ)^50))) (inc : ({31,47} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,11,17,23,43,67,83,257,331,661,8191} : Finset ℕ)) : False := by
  apply low_node h inc ban ({127,131071,524287} : Finset ℕ) ({31,47} : Finset ℕ) ({2,3,5,11} : Finset ℕ)
    1 191 14 (fun q : ℕ => if q=31 then 61 else if q=47 then 204 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n38 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤2) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (2313/2048-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤2313/2048+1/(2:ℚ)^50))) (inc : ({23,31,61,127} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,11,17,43,47,67,83,137,257,331,661,8191} : Finset ℕ)) : False := by
  apply low_node h inc ban ({131071,524287} : Finset ℕ) ({23,61,127} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
    1 191 42 (fun q : ℕ => if q=23 then 367 else if q=61 then 487 else if q=127 then 621 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n37 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤2) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (2313/2048-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤2313/2048+1/(2:ℚ)^50))) (inc : ({23,31,61,127,137} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,11,17,43,47,67,83,257,331,661,8191} : Finset ℕ)) : False := by
  apply low_node h inc ban ({131071,524287} : Finset ℕ) ({61,127,137} : Finset ℕ) ({2,3,11} : Finset ℕ)
    0 2 62 (fun q : ℕ => if q=61 then 376 else if q=127 then 376 else if q=137 then 376 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n34 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤2) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (2313/2048-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤2313/2048+1/(2:ℚ)^50))) (inc : ({23,31} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,11,17,43,47,67,83,257,331,661,8191} : Finset ℕ)) : False := by
  have n36 (inc : ({23,31,61,127} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,47,67,83,257,331,661,8191} : Finset ℕ)) : False := by
    by_cases hQ : 137∈Q
    · apply n37 h ?_ ban
      rw [show ({23,31,61,127,137} : Finset ℕ)=insert 137 ({23,31,61,127} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n38 h inc
      rw [show ({3,5,7,11,17,43,47,67,83,137,257,331,661,8191} : Finset ℕ)=insert 137 ({3,5,7,11,17,43,47,67,83,257,331,661,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n39 (inc : ({23,31,61} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,47,67,83,127,257,331,661,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({23,61} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
      1 191 31 (fun q : ℕ => if q=23 then 137 else if q=61 then 333 else 2)
    all_goals decide +kernel
  have n35 (inc : ({23,31,61} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,47,67,83,257,331,661,8191} : Finset ℕ)) : False := by
    by_cases hQ : 127∈Q
    · apply n36 ?_ ban
      rw [show ({23,31,61,127} : Finset ℕ)=insert 127 ({23,31,61} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n39 inc
      rw [show ({3,5,7,11,17,43,47,67,83,127,257,331,661,8191} : Finset ℕ)=insert 127 ({3,5,7,11,17,43,47,67,83,257,331,661,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n40 (inc : ({23,31} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,47,61,67,83,257,331,661,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,131071,524287} : Finset ℕ) ({23,31} : Finset ℕ) ({2,3,5,7,13} : Finset ℕ)
      1 191 20 (fun q : ℕ => if q=23 then 137 else if q=31 then 307 else 2)
    all_goals decide +kernel
  by_cases hQ : 61∈Q
  · apply n35 ?_ ban
    rw [show ({23,31,61} : Finset ℕ)=insert 61 ({23,31} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n40 inc
    rw [show ({3,5,7,11,17,43,47,61,67,83,257,331,661,8191} : Finset ℕ)=insert 61 ({3,5,7,11,17,43,47,67,83,257,331,661,8191} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n32 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤2) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (2313/2048-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤2313/2048+1/(2:ℚ)^50))) (inc : ({23,31,47,61} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,11,17,43,67,83,127,257,331,367,661,8191} : Finset ℕ)) : False := by
  apply low_node h inc ban ({131071,524287} : Finset ℕ) ({23,47,61} : Finset ℕ) ({3,11} : Finset ℕ)
    0 2 98 (fun q : ℕ => if q=23 then 675 else if q=47 then 675 else if q=61 then 487 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n27 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤2) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (2313/2048-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤2313/2048+1/(2:ℚ)^50))) (inc : ({23,31,47,61,367} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,11,17,43,67,83,127,257,331,661,8191} : Finset ℕ)) : False := by
  have n29 (inc : ({23,31,47,61,367,487,733} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,67,83,127,257,331,661,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({47,487,733} : Finset ℕ) ({2,3,5,7} : Finset ℕ)
      0 2 254 (fun q : ℕ => if q=47 then 751 else if q=487 then 3222 else if q=733 then 3222 else 2)
    all_goals decide +kernel
  have n30 (inc : ({23,31,47,61,367,487} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,67,83,127,257,331,661,733,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({47,367,487} : Finset ℕ) ({2,3,7} : Finset ℕ)
      0 2 188 (fun q : ℕ => if q=47 then 751 else if q=367 then 1536 else if q=487 then 1536 else 2)
    all_goals decide +kernel
  have n28 (inc : ({23,31,47,61,367,487} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,67,83,127,257,331,661,8191} : Finset ℕ)) : False := by
    by_cases hQ : 733∈Q
    · apply n29 ?_ ban
      rw [show ({23,31,47,61,367,487,733} : Finset ℕ)=insert 733 ({23,31,47,61,367,487} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n30 inc
      rw [show ({3,5,7,11,17,43,67,83,127,257,331,661,733,8191} : Finset ℕ)=insert 733 ({3,5,7,11,17,43,67,83,127,257,331,661,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n31 (inc : ({23,31,47,61,367} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,67,83,127,257,331,487,661,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({47,61,367} : Finset ℕ) ({2,3,11} : Finset ℕ)
      0 2 135 (fun q : ℕ => if q=47 then 751 else if q=61 then 1038 else if q=367 then 733 else 2)
    all_goals decide +kernel
  by_cases hQ : 487∈Q
  · apply n28 ?_ ban
    rw [show ({23,31,47,61,367,487} : Finset ℕ)=insert 487 ({23,31,47,61,367} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n31 inc
    rw [show ({3,5,7,11,17,43,67,83,127,257,331,487,661,8191} : Finset ℕ)=insert 487 ({3,5,7,11,17,43,67,83,127,257,331,661,8191} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n22 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤2) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (2313/2048-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤2313/2048+1/(2:ℚ)^50))) (inc : ({23,31,47,61,127,751} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,487,661,1471,1951,8191} : Finset ℕ)) : False := by
  apply low_node h inc ban ({131071,524287} : Finset ℕ) ({23,61,127,751} : Finset ℕ) ({2,3,7,17,19,31,37} : Finset ℕ)
    0 2 1128 (fun q : ℕ => if q=23 then 11246 else if q=61 then 11246 else if q=127 then 11246 else if q=751 then 6007 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n19 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤2) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (2313/2048-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤2313/2048+1/(2:ℚ)^50))) (inc : ({23,31,47,61,127,751,1951} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,487,661,1471,8191} : Finset ℕ)) : False := by
  have n20 (inc : ({23,31,47,61,127,751,1951,6007} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,487,661,1471,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({23,127,1951,6007} : Finset ℕ) ({2,3,5,7,11,41} : Finset ℕ)
      0 2 4837 (fun q : ℕ => if q=23 then 94207 else if q=127 then 104603 else if q=1951 then 15607 else if q=6007 then 104603 else 2)
    all_goals decide +kernel
  have n21 (inc : ({23,31,47,61,127,751,1951} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,487,661,1471,6007,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({23,127,751,1951} : Finset ℕ) ({2,3,5,7,11,17,47} : Finset ℕ)
      0 2 2679 (fun q : ℕ => if q=23 then 26558 else if q=127 then 26558 else if q=751 then 26558 else if q=1951 then 15607 else 2)
    all_goals decide +kernel
  by_cases hQ : 6007∈Q
  · apply n20 ?_ ban
    rw [show ({23,31,47,61,127,751,1951,6007} : Finset ℕ)=insert 6007 ({23,31,47,61,127,751,1951} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n21 inc
    rw [show ({3,5,7,11,17,43,67,83,257,331,487,661,1471,6007,8191} : Finset ℕ)=insert 6007 ({3,5,7,11,17,43,67,83,257,331,487,661,1471,8191} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n17 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤2) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (2313/2048-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤2313/2048+1/(2:ℚ)^50))) (inc : ({23,31,47,61,127,751,1471} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,487,661,6007,8191} : Finset ℕ)) : False := by
  apply low_node h inc ban ({131071,524287} : Finset ℕ) ({61,127,751,1471} : Finset ℕ) ({2,3,5,7,37,97,103} : Finset ℕ)
    0 2 4853 (fun q : ℕ => if q=61 then 15493 else if q=127 then 103747 else if q=751 then 103747 else if q=1471 then 103747 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n14 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤2) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (2313/2048-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤2313/2048+1/(2:ℚ)^50))) (inc : ({23,31,47,61,127,751,1471,6007} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,487,661,8191} : Finset ℕ)) : False := by
  have n15 (inc : ({23,31,47,61,127,751,1471,6007,31231} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,487,661,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({524287} : Finset ℕ) ({127,1471,6007,31231} : Finset ℕ) ({2,3,5,7,11,13,17,19,97} : Finset ℕ)
      0 2 132847 (fun q : ℕ => if q=127 then 2159110 else if q=1471 then 2159110 else if q=6007 then 2159110 else if q=31231 then 2159110 else 2)
    all_goals decide +kernel
  have n16 (inc : ({23,31,47,61,127,751,1471,6007} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,487,661,8191,31231} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({61,127,1471,6007} : Finset ℕ) ({2,3,5,7,11,13,19,103} : Finset ℕ)
      0 2 25286 (fun q : ℕ => if q=61 then 179461 else if q=127 then 643722 else if q=1471 then 643722 else if q=6007 then 643722 else 2)
    all_goals decide +kernel
  by_cases hQ : 31231∈Q
  · apply n15 ?_ ban
    rw [show ({23,31,47,61,127,751,1471,6007,31231} : Finset ℕ)=insert 31231 ({23,31,47,61,127,751,1471,6007} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n16 inc
    rw [show ({3,5,7,11,17,43,67,83,257,331,487,661,8191,31231} : Finset ℕ)=insert 31231 ({3,5,7,11,17,43,67,83,257,331,487,661,8191} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n11 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤2) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (2313/2048-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤2313/2048+1/(2:ℚ)^50))) (inc : ({23,31,47,61,127} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,487,661,8191} : Finset ℕ)) : False := by
  have n13 (inc : ({23,31,47,61,127,751,1471} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,487,661,8191} : Finset ℕ)) : False := by
    by_cases hQ : 6007∈Q
    · apply n14 h ?_ ban
      rw [show ({23,31,47,61,127,751,1471,6007} : Finset ℕ)=insert 6007 ({23,31,47,61,127,751,1471} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n17 h inc
      rw [show ({3,5,7,11,17,43,67,83,257,331,487,661,6007,8191} : Finset ℕ)=insert 6007 ({3,5,7,11,17,43,67,83,257,331,487,661,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n18 (inc : ({23,31,47,61,127,751} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,487,661,1471,8191} : Finset ℕ)) : False := by
    by_cases hQ : 1951∈Q
    · apply n19 h ?_ ban
      rw [show ({23,31,47,61,127,751,1951} : Finset ℕ)=insert 1951 ({23,31,47,61,127,751} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n22 h inc
      rw [show ({3,5,7,11,17,43,67,83,257,331,487,661,1471,1951,8191} : Finset ℕ)=insert 1951 ({3,5,7,11,17,43,67,83,257,331,487,661,1471,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n12 (inc : ({23,31,47,61,127,751} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,487,661,8191} : Finset ℕ)) : False := by
    by_cases hQ : 1471∈Q
    · apply n13 ?_ ban
      rw [show ({23,31,47,61,127,751,1471} : Finset ℕ)=insert 1471 ({23,31,47,61,127,751} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n18 inc
      rw [show ({3,5,7,11,17,43,67,83,257,331,487,661,1471,8191} : Finset ℕ)=insert 1471 ({3,5,7,11,17,43,67,83,257,331,487,661,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n24 (inc : ({23,31,47,61,127,1471} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,487,661,751,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({47,61,127,1471} : Finset ℕ) ({2,3,5,7,17,31} : Finset ℕ)
      0 2 650 (fun q : ℕ => if q=47 then 11467 else if q=61 then 1951 else if q=127 then 12576 else if q=1471 then 12576 else 2)
    all_goals decide +kernel
  have n25 (inc : ({23,31,47,61,127} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,487,661,751,1471,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({23,47,61,127} : Finset ℕ) ({2,3,5,17,31} : Finset ℕ)
      0 2 450 (fun q : ℕ => if q=23 then 2161 else if q=47 then 11467 else if q=61 then 1951 else if q=127 then 27721 else 2)
    all_goals decide +kernel
  have n23 (inc : ({23,31,47,61,127} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,487,661,751,8191} : Finset ℕ)) : False := by
    by_cases hQ : 1471∈Q
    · apply n24 ?_ ban
      rw [show ({23,31,47,61,127,1471} : Finset ℕ)=insert 1471 ({23,31,47,61,127} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n25 inc
      rw [show ({3,5,7,11,17,43,67,83,257,331,487,661,751,1471,8191} : Finset ℕ)=insert 1471 ({3,5,7,11,17,43,67,83,257,331,487,661,751,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  by_cases hQ : 751∈Q
  · apply n12 ?_ ban
    rw [show ({23,31,47,61,127,751} : Finset ℕ)=insert 751 ({23,31,47,61,127} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n23 inc
    rw [show ({3,5,7,11,17,43,67,83,257,331,487,661,751,8191} : Finset ℕ)=insert 751 ({3,5,7,11,17,43,67,83,257,331,487,661,8191} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n6 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤2) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (2313/2048-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤2313/2048+1/(2:ℚ)^50))) (inc : ({23,31,47,61,127,487} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,661,8191} : Finset ℕ)) : False := by
  have n7 (inc : ({23,31,47,61,127,487,8647} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,661,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({127,487,8647} : Finset ℕ) ({2,3,5,7} : Finset ℕ)
      0 2 20270 (fun q : ℕ => if q=127 then 198337 else if q=487 then 198337 else if q=8647 then 198337 else 2)
    all_goals decide +kernel
  have n9 (inc : ({23,31,47,61,127,487,15583} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,661,8191,8647} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({23,47,127,15583} : Finset ℕ) ({2,3,5,7,11,17,43,53} : Finset ℕ)
      0 2 9919 (fun q : ℕ => if q=23 then 34591 else if q=47 then 251015 else if q=127 then 251015 else if q=15583 then 251015 else 2)
    all_goals decide +kernel
  have n10 (inc : ({23,31,47,61,127,487} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,661,8191,8647,15583} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({23,47,127,487} : Finset ℕ) ({2,3,5,7,11,17,53} : Finset ℕ)
      0 2 6061 (fun q : ℕ => if q=23 then 34591 else if q=47 then 68125 else if q=127 then 68125 else if q=487 then 68125 else 2)
    all_goals decide +kernel
  have n8 (inc : ({23,31,47,61,127,487} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,661,8191,8647} : Finset ℕ)) : False := by
    by_cases hQ : 15583∈Q
    · apply n9 ?_ ban
      rw [show ({23,31,47,61,127,487,15583} : Finset ℕ)=insert 15583 ({23,31,47,61,127,487} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n10 inc
      rw [show ({3,5,7,11,17,43,67,83,257,331,661,8191,8647,15583} : Finset ℕ)=insert 15583 ({3,5,7,11,17,43,67,83,257,331,661,8191,8647} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  by_cases hQ : 8647∈Q
  · apply n7 ?_ ban
    rw [show ({23,31,47,61,127,487,8647} : Finset ℕ)=insert 8647 ({23,31,47,61,127,487} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n8 inc
    rw [show ({3,5,7,11,17,43,67,83,257,331,661,8191,8647} : Finset ℕ)=insert 8647 ({3,5,7,11,17,43,67,83,257,331,661,8191} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n3 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤2) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (2313/2048-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤2313/2048+1/(2:ℚ)^50))) (inc : ({23,31,47} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,661,8191} : Finset ℕ)) : False := by
  have n5 (inc : ({23,31,47,61,127} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,661,8191} : Finset ℕ)) : False := by
    by_cases hQ : 487∈Q
    · apply n6 h ?_ ban
      rw [show ({23,31,47,61,127,487} : Finset ℕ)=insert 487 ({23,31,47,61,127} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n11 h inc
      rw [show ({3,5,7,11,17,43,67,83,257,331,487,661,8191} : Finset ℕ)=insert 487 ({3,5,7,11,17,43,67,83,257,331,661,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n26 (inc : ({23,31,47,61} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,67,83,127,257,331,661,8191} : Finset ℕ)) : False := by
    by_cases hQ : 367∈Q
    · apply n27 h ?_ ban
      rw [show ({23,31,47,61,367} : Finset ℕ)=insert 367 ({23,31,47,61} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n32 h inc
      rw [show ({3,5,7,11,17,43,67,83,127,257,331,367,661,8191} : Finset ℕ)=insert 367 ({3,5,7,11,17,43,67,83,127,257,331,661,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n4 (inc : ({23,31,47,61} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,661,8191} : Finset ℕ)) : False := by
    by_cases hQ : 127∈Q
    · apply n5 ?_ ban
      rw [show ({23,31,47,61,127} : Finset ℕ)=insert 127 ({23,31,47,61} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n26 inc
      rw [show ({3,5,7,11,17,43,67,83,127,257,331,661,8191} : Finset ℕ)=insert 127 ({3,5,7,11,17,43,67,83,257,331,661,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n33 (inc : ({23,31,47} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,61,67,83,257,331,661,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,131071,524287} : Finset ℕ) ({23,31,47} : Finset ℕ) ({2,3,7,11,13} : Finset ℕ)
      0 2 37 (fun q : ℕ => if q=23 then 367 else if q=31 then 820 else if q=47 then 751 else 2)
    all_goals decide +kernel
  by_cases hQ : 61∈Q
  · apply n4 ?_ ban
    rw [show ({23,31,47,61} : Finset ℕ)=insert 61 ({23,31,47} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n33 inc
    rw [show ({3,5,7,11,17,43,61,67,83,257,331,661,8191} : Finset ℕ)=insert 61 ({3,5,7,11,17,43,67,83,257,331,661,8191} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n0 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤2) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (2313/2048-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤2313/2048+1/(2:ℚ)^50))) (inc : (∅ : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,661,8191} : Finset ℕ)) : False := by
  have n2 (inc : ({23,31} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,661,8191} : Finset ℕ)) : False := by
    by_cases hQ : 47∈Q
    · apply n3 h ?_ ban
      rw [show ({23,31,47} : Finset ℕ)=insert 47 ({23,31} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n34 h inc
      rw [show ({3,5,7,11,17,43,47,67,83,257,331,661,8191} : Finset ℕ)=insert 47 ({3,5,7,11,17,43,67,83,257,331,661,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n41 (inc : ({23} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,31,43,67,83,257,331,661,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,131071,524287} : Finset ℕ) ({23} : Finset ℕ) ({2,3,7} : Finset ℕ)
      1 47 12 (fun q : ℕ => if q=23 then 97 else 2)
    all_goals decide +kernel
  have n1 (inc : ({23} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,661,8191} : Finset ℕ)) : False := by
    by_cases hQ : 31∈Q
    · apply n2 ?_ ban
      rw [show ({23,31} : Finset ℕ)=insert 31 ({23} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n41 inc
      rw [show ({3,5,7,11,17,31,43,67,83,257,331,661,8191} : Finset ℕ)=insert 31 ({3,5,7,11,17,43,67,83,257,331,661,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n43 (inc : ({31} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,23,43,67,83,257,331,661,8191} : Finset ℕ)) : False := by
    by_cases hQ : 47∈Q
    · apply n44 h ?_ ban
      rw [show ({31,47} : Finset ℕ)=insert 47 ({31} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n45 h inc
      rw [show ({3,5,7,11,17,23,43,47,67,83,257,331,661,8191} : Finset ℕ)=insert 47 ({3,5,7,11,17,23,43,67,83,257,331,661,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n50 (inc : (∅ : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,23,31,43,67,83,257,331,661,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,131071,524287} : Finset ℕ) (∅ : Finset ℕ) ({2,5} : Finset ℕ)
      2 38 7 (fun q : ℕ => 2)
    all_goals decide +kernel
  have n42 (inc : (∅ : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,23,43,67,83,257,331,661,8191} : Finset ℕ)) : False := by
    by_cases hQ : 31∈Q
    · apply n43 ?_ ban
      rw [show ({31} : Finset ℕ)=insert 31 (∅ : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n50 inc
      rw [show ({3,5,7,11,17,23,31,43,67,83,257,331,661,8191} : Finset ℕ)=insert 31 ({3,5,7,11,17,23,43,67,83,257,331,661,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  by_cases hQ : 23∈Q
  · apply n1 ?_ ban
    rw [show ({23} : Finset ℕ)=insert 23 (∅ : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n42 inc
    rw [show ({3,5,7,11,17,23,43,67,83,257,331,661,8191} : Finset ℕ)=insert 23 ({3,5,7,11,17,43,67,83,257,331,661,8191} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem exclusion {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤2) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (2313/2048-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤2313/2048+1/(2:ℚ)^50)))
    (inc : (∅ : Finset ℕ)⊆Q) (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,661,8191} : Finset ℕ)) : False := n0 h inc ban
end ElevenEightFirstNeeds8191
namespace ElevenEightLaterNumeric
open Finset E5RemainderLeaves



set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem low_node {Q K D : Finset ℕ} {v : ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤v) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (81/64-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤81/64+1/(2:ℚ)^50)))
    (sub : K⊆Q) (ban : Disjoint Q D)
    (J R factors : Finset ℕ) (t g z : ℕ) (f : ℕ→ℕ)
    (root : (fun K : Finset ℕ => K.filter (fun q => ∀p∈K,¬q∣p+1)) K=R)
    (cost : (∑p∈K,(p+1).factorization 3)+t=v)
    (jpos : ∀p∈J,2≤p) (sz : ∀q∈R,2≤f q ∧ f q≤2^30) (gs : 2≤g ∧ g≤2^30)
    (ms : ∀p∈({3,7,31,127,8191,131071,524287}:Finset ℕ),p∈K ∨ p∈D ∨ p∈J ∨ (81/64+1/(2:ℚ)^50)<(fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) K*(((p:ℚ)+1)/p))
    (zp : 0<z) (cut : (81/64+1/(2:ℚ)^50)<(fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) K*(((z:ℚ)+1)/z))
    (cert : ∀W∈R.powerset,∀c : Fin (t+1),∀e : Fin 32,
      let p:=2^e.val*3^c.val*(∏q∈W,q)-1
      (if wn : W.Nonempty then f (W.min' wn) else g)≤p ∨ (W=∅ ∧ c.val=0) ∨
      p∈K ∨ p∈D ∨ (0<p ∧ p≤z) ∨ ∃d∈factors,1<d ∧ d<p ∧ d∣p)
    (gap : (fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) K*(((∏q∈R,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) (f q))*(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) g^t)*((∏p∈J,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p)*(536870912/536870908)))<(81/64-1/(2:ℚ)^50)) :
    False := by
  have budget : (∑p∈Q\K,(p+1).factorization 3)≤t := by
    have dif : (∑p∈Q\K,(p+1).factorization 3)+(∑p∈K,(p+1).factorization 3)=∑p∈Q,(p+1).factorization 3 :=
      sum_sdiff sub
    have total := h.2.1
    omega
  have s : ∀q∈(fun K : Finset ℕ => K.filter (fun q => ∀p∈K,¬q∣p+1)) K,2≤f q ∧ f q≤2^30 := root ▸ sz
  have ready := E5RemainderLeaves.multi_upper (K:=K) (D:=D) (J:=J) (hi:=(81/64+1/(2:ℚ)^50)) (t:=t) (g:=g)
    f sub ban h.1 budget h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.2 jpos s gs ms (by
      rw [root]
      intro W hw c e
      let p := 2^e.val*3^c.val*(∏q∈W,q)-1
      rcases cert W hw c e with a|a|a|a|a|⟨d,_,above,below,dvd⟩
      · exact Or.inl a
      · exact Or.inr (Or.inl a)
      · exact Or.inr (Or.inr (Or.inl a))
      · exact Or.inr (Or.inr (Or.inr (Or.inl a)))
      · apply Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (cut.trans_le ?_)))))
        apply mul_le_mul_of_nonneg_left _ (prod_nonneg (fun x _ => by positivity))
        have hz : (0:ℚ)<z := by exact_mod_cast zp
        have hp : (0:ℚ)<p := by exact_mod_cast a.1
        apply (div_le_div_iff₀ hz hp).2
        have q : (p:ℚ)≤z := by exact_mod_cast a.2
        change ((z:ℚ)+1)*p≤((p:ℚ)+1)*z
        nlinarith only [q]
      · apply Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))
        intro hp
        rcases (Nat.dvd_prime hp).mp dvd with d1|de <;> omega)
  rw [root] at ready
  exact (not_lt_of_ge h.2.2.2.2.2.1) (ready.trans_lt gap)

end ElevenEightLaterNumeric
namespace ElevenEightLaterNeedsOne
open Finset E5RemainderLeaves ElevenEightLaterNumeric

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n210 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤4) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (81/64-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤81/64+1/(2:ℚ)^50))) (inc : ({5} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,53,59,67,71,79,83,89,107,127,257,331,661,8191} : Finset ℕ)) : False := by
  apply low_node h inc ban ({131071,524287} : Finset ℕ) ({5} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
    3 151 18 (fun q : ℕ => if q=5 then 151 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n209 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤4) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (81/64-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤81/64+1/(2:ℚ)^50))) (inc : ({5,127} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,53,59,67,71,79,83,89,107,257,331,661,8191} : Finset ℕ)) : False := by
  apply low_node h inc ban ({131071,524287} : Finset ℕ) ({5,127} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
    3 191 21 (fun q : ℕ => if q=5 then 179 else if q=127 then 716 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n204 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤4) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (81/64-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤81/64+1/(2:ℚ)^50))) (inc : ({5} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,53,59,67,71,79,83,257,331,661,8191} : Finset ℕ)) : False := by
  have n205 (inc : ({5,89} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,53,59,67,71,79,83,257,331,661,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,131071,524287} : Finset ℕ) ({89} : Finset ℕ) ({2,5} : Finset ℕ)
      1 153 23 (fun q : ℕ => if q=89 then 153 else 2)
    all_goals decide +kernel
  have n207 (inc : ({5,107} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,53,59,67,71,79,83,89,257,331,661,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,131071,524287} : Finset ℕ) ({5,107} : Finset ℕ) ({2,3} : Finset ℕ)
      0 2 22 (fun q : ℕ => if q=5 then 142 else if q=107 then 142 else 2)
    all_goals decide +kernel
  have n208 (inc : ({5} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,53,59,67,71,79,83,89,107,257,331,661,8191} : Finset ℕ)) : False := by
    by_cases hQ : 127∈Q
    · apply n209 h ?_ ban
      rw [show ({5,127} : Finset ℕ)=insert 127 ({5} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n210 h inc
      rw [show ({3,7,11,17,19,23,29,31,43,47,53,59,67,71,79,83,89,107,127,257,331,661,8191} : Finset ℕ)=insert 127 ({3,7,11,17,19,23,29,31,43,47,53,59,67,71,79,83,89,107,257,331,661,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n206 (inc : ({5} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,53,59,67,71,79,83,89,257,331,661,8191} : Finset ℕ)) : False := by
    by_cases hQ : 107∈Q
    · apply n207 ?_ ban
      rw [show ({5,107} : Finset ℕ)=insert 107 ({5} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n208 inc
      rw [show ({3,7,11,17,19,23,29,31,43,47,53,59,67,71,79,83,89,107,257,331,661,8191} : Finset ℕ)=insert 107 ({3,7,11,17,19,23,29,31,43,47,53,59,67,71,79,83,89,257,331,661,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  by_cases hQ : 89∈Q
  · apply n205 ?_ ban
    rw [show ({5,89} : Finset ℕ)=insert 89 ({5} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n206 inc
    rw [show ({3,7,11,17,19,23,29,31,43,47,53,59,67,71,79,83,89,257,331,661,8191} : Finset ℕ)=insert 89 ({3,7,11,17,19,23,29,31,43,47,53,59,67,71,79,83,257,331,661,8191} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n203 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤4) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (81/64-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤81/64+1/(2:ℚ)^50))) (inc : ({5,79} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,53,59,67,71,83,107,127,157,257,331,661,8191} : Finset ℕ)) : False := by
  apply low_node h inc ban ({131071,524287} : Finset ℕ) ({79} : Finset ℕ) ({2,5,11} : Finset ℕ)
    3 191 24 (fun q : ℕ => if q=79 then 217 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n200 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤4) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (81/64-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤81/64+1/(2:ℚ)^50))) (inc : ({5,79,157} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,53,59,67,71,83,107,127,257,331,661,8191} : Finset ℕ)) : False := by
  have n201 (inc : ({5,79,157,191} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,53,59,67,71,83,107,127,257,331,661,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({157,191} : Finset ℕ) ({2,5,11} : Finset ℕ)
      2 276 33 (fun q : ℕ => if q=157 then 276 else if q=191 then 276 else 2)
    all_goals decide +kernel
  have n202 (inc : ({5,79,157} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,53,59,67,71,83,107,127,191,257,331,661,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({157} : Finset ℕ) ({2,5,11} : Finset ℕ)
      3 234 28 (fun q : ℕ => if q=157 then 234 else 2)
    all_goals decide +kernel
  by_cases hQ : 191∈Q
  · apply n201 ?_ ban
    rw [show ({5,79,157,191} : Finset ℕ)=insert 191 ({5,79,157} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n202 inc
    rw [show ({3,7,11,17,19,23,29,31,43,47,53,59,67,71,83,107,127,191,257,331,661,8191} : Finset ℕ)=insert 191 ({3,7,11,17,19,23,29,31,43,47,53,59,67,71,83,107,127,257,331,661,8191} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n196 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤4) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (81/64-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤81/64+1/(2:ℚ)^50))) (inc : ({5,79,127} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,53,59,67,71,83,107,157,257,331,661,8191} : Finset ℕ)) : False := by
  have n197 (inc : ({5,79,127,191} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,53,59,67,71,83,107,157,257,331,661,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({79,127,191} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
      2 363 35 (fun q : ℕ => if q=79 then 363 else if q=127 then 363 else if q=191 then 363 else 2)
    all_goals decide +kernel
  have n198 (inc : ({5,79,127} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,53,59,67,71,83,107,157,191,257,331,661,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({79,127} : Finset ℕ) ({2,5,7,11} : Finset ℕ)
      3 305 29 (fun q : ℕ => if q=79 then 305 else if q=127 then 305 else 2)
    all_goals decide +kernel
  by_cases hQ : 191∈Q
  · apply n197 ?_ ban
    rw [show ({5,79,127,191} : Finset ℕ)=insert 191 ({5,79,127} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n198 inc
    rw [show ({3,7,11,17,19,23,29,31,43,47,53,59,67,71,83,107,157,191,257,331,661,8191} : Finset ℕ)=insert 191 ({3,7,11,17,19,23,29,31,43,47,53,59,67,71,83,107,157,257,331,661,8191} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n193 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤4) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (81/64-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤81/64+1/(2:ℚ)^50))) (inc : ({5,79,127,157} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,53,59,67,71,83,107,257,331,661,8191} : Finset ℕ)) : False := by
  have n194 (inc : ({5,79,127,157,191} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,53,59,67,71,83,107,257,331,661,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({127,157,191} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
      2 383 46 (fun q : ℕ => if q=127 then 761 else if q=157 then 313 else if q=191 then 1130 else 2)
    all_goals decide +kernel
  have n195 (inc : ({5,79,127,157} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,53,59,67,71,83,107,191,257,331,661,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({127,157} : Finset ℕ) ({2,5,7,11} : Finset ℕ)
      3 383 37 (fun q : ℕ => if q=127 then 455 else if q=157 then 313 else 2)
    all_goals decide +kernel
  by_cases hQ : 191∈Q
  · apply n194 ?_ ban
    rw [show ({5,79,127,157,191} : Finset ℕ)=insert 191 ({5,79,127,157} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n195 inc
    rw [show ({3,7,11,17,19,23,29,31,43,47,53,59,67,71,83,107,191,257,331,661,8191} : Finset ℕ)=insert 191 ({3,7,11,17,19,23,29,31,43,47,53,59,67,71,83,107,257,331,661,8191} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n189 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤4) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (81/64-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤81/64+1/(2:ℚ)^50))) (inc : ({5,79} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,53,59,67,71,83,257,331,661,8191} : Finset ℕ)) : False := by
  have n190 (inc : ({5,79,107} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,53,59,67,71,83,257,331,661,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,131071,524287} : Finset ℕ) ({79,107} : Finset ℕ) ({2,3,7} : Finset ℕ)
      0 2 31 (fun q : ℕ => if q=79 then 157 else if q=107 then 701 else 2)
    all_goals decide +kernel
  have n192 (inc : ({5,79,127} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,53,59,67,71,83,107,257,331,661,8191} : Finset ℕ)) : False := by
    by_cases hQ : 157∈Q
    · apply n193 h ?_ ban
      rw [show ({5,79,127,157} : Finset ℕ)=insert 157 ({5,79,127} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n196 h inc
      rw [show ({3,7,11,17,19,23,29,31,43,47,53,59,67,71,83,107,157,257,331,661,8191} : Finset ℕ)=insert 157 ({3,7,11,17,19,23,29,31,43,47,53,59,67,71,83,107,257,331,661,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n199 (inc : ({5,79} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,53,59,67,71,83,107,127,257,331,661,8191} : Finset ℕ)) : False := by
    by_cases hQ : 157∈Q
    · apply n200 h ?_ ban
      rw [show ({5,79,157} : Finset ℕ)=insert 157 ({5,79} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n203 h inc
      rw [show ({3,7,11,17,19,23,29,31,43,47,53,59,67,71,83,107,127,157,257,331,661,8191} : Finset ℕ)=insert 157 ({3,7,11,17,19,23,29,31,43,47,53,59,67,71,83,107,127,257,331,661,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n191 (inc : ({5,79} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,53,59,67,71,83,107,257,331,661,8191} : Finset ℕ)) : False := by
    by_cases hQ : 127∈Q
    · apply n192 ?_ ban
      rw [show ({5,79,127} : Finset ℕ)=insert 127 ({5,79} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n199 inc
      rw [show ({3,7,11,17,19,23,29,31,43,47,53,59,67,71,83,107,127,257,331,661,8191} : Finset ℕ)=insert 127 ({3,7,11,17,19,23,29,31,43,47,53,59,67,71,83,107,257,331,661,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  by_cases hQ : 107∈Q
  · apply n190 ?_ ban
    rw [show ({5,79,107} : Finset ℕ)=insert 107 ({5,79} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n191 inc
    rw [show ({3,7,11,17,19,23,29,31,43,47,53,59,67,71,83,107,257,331,661,8191} : Finset ℕ)=insert 107 ({3,7,11,17,19,23,29,31,43,47,53,59,67,71,83,257,331,661,8191} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n185 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤4) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (81/64-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤81/64+1/(2:ℚ)^50))) (inc : ({5,71} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,53,59,67,79,83,257,331,661,8191} : Finset ℕ)) : False := by
  have n186 (inc : ({5,71,127} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,53,59,67,79,83,257,331,661,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({5,71,127} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
      1 191 31 (fun q : ℕ => if q=5 then 239 else if q=71 then 283 else if q=127 then 365 else 2)
    all_goals decide +kernel
  have n187 (inc : ({5,71} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,53,59,67,79,83,127,257,331,661,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({5,71} : Finset ℕ) ({2,3,5,7} : Finset ℕ)
      1 153 24 (fun q : ℕ => if q=5 then 153 else if q=71 then 153 else 2)
    all_goals decide +kernel
  by_cases hQ : 127∈Q
  · apply n186 ?_ ban
    rw [show ({5,71,127} : Finset ℕ)=insert 127 ({5,71} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n187 inc
    rw [show ({3,7,11,17,19,23,29,31,43,47,53,59,67,79,83,127,257,331,661,8191} : Finset ℕ)=insert 127 ({3,7,11,17,19,23,29,31,43,47,53,59,67,79,83,257,331,661,8191} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n183 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤4) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (81/64-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤81/64+1/(2:ℚ)^50))) (inc : ({5,71,79,157} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,53,59,67,83,127,191,257,331,661,8191} : Finset ℕ)) : False := by
  apply low_node h inc ban ({131071,524287} : Finset ℕ) ({71,157} : Finset ℕ) ({2,3,5} : Finset ℕ)
    1 303 48 (fun q : ℕ => if q=71 then 283 else if q=157 then 303 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n182 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤4) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (81/64-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤81/64+1/(2:ℚ)^50))) (inc : ({5,71,79,157,191} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,53,59,67,83,127,257,331,661,8191} : Finset ℕ)) : False := by
  apply low_node h inc ban ({131071,524287} : Finset ℕ) ({71,157,191} : Finset ℕ) ({2,3,7} : Finset ℕ)
    0 2 65 (fun q : ℕ => if q=71 then 283 else if q=157 then 313 else if q=191 then 1226 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n179 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤4) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (81/64-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤81/64+1/(2:ℚ)^50))) (inc : ({5,71,79,127} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,53,59,67,83,157,191,257,331,661,8191} : Finset ℕ)) : False := by
  apply low_node h inc ban ({131071,524287} : Finset ℕ) ({71,79,127} : Finset ℕ) ({2,3,5,11} : Finset ℕ)
    1 383 52 (fun q : ℕ => if q=71 then 283 else if q=79 then 613 else if q=127 then 613 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n178 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤4) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (81/64-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤81/64+1/(2:ℚ)^50))) (inc : ({5,71,79,127,191} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,53,59,67,83,157,257,331,661,8191} : Finset ℕ)) : False := by
  apply low_node h inc ban ({131071,524287} : Finset ℕ) ({71,79,127,191} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
    0 2 72 (fun q : ℕ => if q=71 then 283 else if q=79 then 631 else if q=127 then 1191 else if q=191 then 1191 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n175 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤4) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (81/64-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤81/64+1/(2:ℚ)^50))) (inc : ({5,71,79,127,157,313} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,53,59,67,83,191,257,283,331,383,661,8191} : Finset ℕ)) : False := by
  apply low_node h inc ban ({131071,524287} : Finset ℕ) ({71,127,313} : Finset ℕ) ({2,3,5,11,13,23} : Finset ℕ)
    1 903 107 (fun q : ℕ => if q=71 then 903 else if q=127 then 761 else if q=313 then 903 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n174 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤4) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (81/64-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤81/64+1/(2:ℚ)^50))) (inc : ({5,71,79,127,157,313,383} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,53,59,67,83,191,257,283,331,661,8191} : Finset ℕ)) : False := by
  apply low_node h inc ban ({131071,524287} : Finset ℕ) ({71,127,313,383} : Finset ℕ) ({2,3,5,11} : Finset ℕ)
    0 2 148 (fun q : ℕ => if q=71 then 1200 else if q=127 then 1200 else if q=313 then 1200 else if q=383 then 1200 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n171 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤4) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (81/64-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤81/64+1/(2:ℚ)^50))) (inc : ({5,71,79,127,157,283} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,53,59,67,83,191,257,313,331,383,661,8191} : Finset ℕ)) : False := by
  apply low_node h inc ban ({131071,524287} : Finset ℕ) ({127,157,283} : Finset ℕ) ({2,3,5,11,13} : Finset ℕ)
    1 956 111 (fun q : ℕ => if q=127 then 761 else if q=157 then 941 else if q=283 then 956 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n170 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤4) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (81/64-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤81/64+1/(2:ℚ)^50))) (inc : ({5,71,79,127,157,283,383} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,53,59,67,83,191,257,313,331,661,8191} : Finset ℕ)) : False := by
  apply low_node h inc ban ({131071,524287} : Finset ℕ) ({127,157,283,383} : Finset ℕ) ({2,3,5,11} : Finset ℕ)
    0 2 156 (fun q : ℕ => if q=127 then 1264 else if q=157 then 1264 else if q=283 then 1264 else if q=383 then 1264 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n168 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤4) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (81/64-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤81/64+1/(2:ℚ)^50))) (inc : ({5,71,79,127,157,283,313} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,53,59,67,83,191,257,331,383,661,8191} : Finset ℕ)) : False := by
  apply low_node h inc ban ({131071,524287} : Finset ℕ) ({127,283,313} : Finset ℕ) ({2,3,5,11,13} : Finset ℕ)
    1 2277 172 (fun q : ℕ => if q=127 then 761 else if q=283 then 1697 else if q=313 then 1877 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n167 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤4) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (81/64-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤81/64+1/(2:ℚ)^50))) (inc : ({5,71,79,127,157,283,313,383} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,53,59,67,83,191,257,331,661,8191} : Finset ℕ)) : False := by
  apply low_node h inc ban ({131071,524287} : Finset ℕ) ({127,283,313,383} : Finset ℕ) ({2,3,5,31} : Finset ℕ)
    0 2 315 (fun q : ℕ => if q=127 then 3854 else if q=283 then 3854 else if q=313 then 2503 else if q=383 then 1531 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n164 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤4) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (81/64-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤81/64+1/(2:ℚ)^50))) (inc : ({5,71,79,127,157} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,53,59,67,83,191,257,331,661,8191} : Finset ℕ)) : False := by
  have n166 (inc : ({5,71,79,127,157,283,313} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,53,59,67,83,191,257,331,661,8191} : Finset ℕ)) : False := by
    by_cases hQ : 383∈Q
    · apply n167 h ?_ ban
      rw [show ({5,71,79,127,157,283,313,383} : Finset ℕ)=insert 383 ({5,71,79,127,157,283,313} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n168 h inc
      rw [show ({3,7,11,17,19,23,29,31,43,47,53,59,67,83,191,257,331,383,661,8191} : Finset ℕ)=insert 383 ({3,7,11,17,19,23,29,31,43,47,53,59,67,83,191,257,331,661,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n169 (inc : ({5,71,79,127,157,283} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,53,59,67,83,191,257,313,331,661,8191} : Finset ℕ)) : False := by
    by_cases hQ : 383∈Q
    · apply n170 h ?_ ban
      rw [show ({5,71,79,127,157,283,383} : Finset ℕ)=insert 383 ({5,71,79,127,157,283} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n171 h inc
      rw [show ({3,7,11,17,19,23,29,31,43,47,53,59,67,83,191,257,313,331,383,661,8191} : Finset ℕ)=insert 383 ({3,7,11,17,19,23,29,31,43,47,53,59,67,83,191,257,313,331,661,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n165 (inc : ({5,71,79,127,157,283} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,53,59,67,83,191,257,331,661,8191} : Finset ℕ)) : False := by
    by_cases hQ : 313∈Q
    · apply n166 ?_ ban
      rw [show ({5,71,79,127,157,283,313} : Finset ℕ)=insert 313 ({5,71,79,127,157,283} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n169 inc
      rw [show ({3,7,11,17,19,23,29,31,43,47,53,59,67,83,191,257,313,331,661,8191} : Finset ℕ)=insert 313 ({3,7,11,17,19,23,29,31,43,47,53,59,67,83,191,257,331,661,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n173 (inc : ({5,71,79,127,157,313} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,53,59,67,83,191,257,283,331,661,8191} : Finset ℕ)) : False := by
    by_cases hQ : 383∈Q
    · apply n174 h ?_ ban
      rw [show ({5,71,79,127,157,313,383} : Finset ℕ)=insert 383 ({5,71,79,127,157,313} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n175 h inc
      rw [show ({3,7,11,17,19,23,29,31,43,47,53,59,67,83,191,257,283,331,383,661,8191} : Finset ℕ)=insert 383 ({3,7,11,17,19,23,29,31,43,47,53,59,67,83,191,257,283,331,661,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n176 (inc : ({5,71,79,127,157} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,53,59,67,83,191,257,283,313,331,661,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({71,127,157} : Finset ℕ) ({2,3,5,11,23} : Finset ℕ)
      1 383 79 (fun q : ℕ => if q=71 then 867 else if q=127 then 761 else if q=157 then 867 else 2)
    all_goals decide +kernel
  have n172 (inc : ({5,71,79,127,157} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,53,59,67,83,191,257,283,331,661,8191} : Finset ℕ)) : False := by
    by_cases hQ : 313∈Q
    · apply n173 ?_ ban
      rw [show ({5,71,79,127,157,313} : Finset ℕ)=insert 313 ({5,71,79,127,157} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n176 inc
      rw [show ({3,7,11,17,19,23,29,31,43,47,53,59,67,83,191,257,283,313,331,661,8191} : Finset ℕ)=insert 313 ({3,7,11,17,19,23,29,31,43,47,53,59,67,83,191,257,283,331,661,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  by_cases hQ : 283∈Q
  · apply n165 ?_ ban
    rw [show ({5,71,79,127,157,283} : Finset ℕ)=insert 283 ({5,71,79,127,157} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n172 inc
    rw [show ({3,7,11,17,19,23,29,31,43,47,53,59,67,83,191,257,283,331,661,8191} : Finset ℕ)=insert 283 ({3,7,11,17,19,23,29,31,43,47,53,59,67,83,191,257,331,661,8191} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n161 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤4) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (81/64-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤81/64+1/(2:ℚ)^50))) (inc : ({5,71,79,127,157,191,283,313} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,53,59,67,83,257,331,661,2503,8191} : Finset ℕ)) : False := by
  apply low_node h inc ban ({131071,524287} : Finset ℕ) ({127,191,283,313} : Finset ℕ) ({3,5,17,31} : Finset ℕ)
    0 2 1824 (fun q : ℕ => if q=127 then 15126 else if q=191 then 15126 else if q=283 then 15126 else if q=313 then 15126 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n158 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤4) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (81/64-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤81/64+1/(2:ℚ)^50))) (inc : ({5,71,79,127,157,191,283,313,2503} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,53,59,67,83,257,331,661,8191} : Finset ℕ)) : False := by
  have n159 (inc : ({5,71,79,127,157,191,283,313,2503,20023} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,53,59,67,83,257,331,661,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({127,191,283,20023} : Finset ℕ) ({2,3,5,7,11,17} : Finset ℕ)
      0 2 10139 (fun q : ℕ => if q=127 then 71881 else if q=191 then 116013 else if q=283 then 116013 else if q=20023 then 116013 else 2)
    all_goals decide +kernel
  have n160 (inc : ({5,71,79,127,157,191,283,313,2503} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,53,59,67,83,257,331,661,8191,20023} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({127,191,283,2503} : Finset ℕ) ({2,3,5,11,17} : Finset ℕ)
      0 2 6730 (fun q : ℕ => if q=127 then 61784 else if q=191 then 61784 else if q=283 then 61784 else if q=2503 then 61784 else 2)
    all_goals decide +kernel
  by_cases hQ : 20023∈Q
  · apply n159 ?_ ban
    rw [show ({5,71,79,127,157,191,283,313,2503,20023} : Finset ℕ)=insert 20023 ({5,71,79,127,157,191,283,313,2503} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n160 inc
    rw [show ({3,7,11,17,19,23,29,31,43,47,53,59,67,83,257,331,661,8191,20023} : Finset ℕ)=insert 20023 ({3,7,11,17,19,23,29,31,43,47,53,59,67,83,257,331,661,8191} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n155 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤4) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (81/64-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤81/64+1/(2:ℚ)^50))) (inc : ({5,71,79,127,157,191} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,53,59,67,83,257,331,661,8191} : Finset ℕ)) : False := by
  have n157 (inc : ({5,71,79,127,157,191,283,313} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,53,59,67,83,257,331,661,8191} : Finset ℕ)) : False := by
    by_cases hQ : 2503∈Q
    · apply n158 h ?_ ban
      rw [show ({5,71,79,127,157,191,283,313,2503} : Finset ℕ)=insert 2503 ({5,71,79,127,157,191,283,313} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n161 h inc
      rw [show ({3,7,11,17,19,23,29,31,43,47,53,59,67,83,257,331,661,2503,8191} : Finset ℕ)=insert 2503 ({3,7,11,17,19,23,29,31,43,47,53,59,67,83,257,331,661,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n162 (inc : ({5,71,79,127,157,191,283} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,53,59,67,83,257,313,331,661,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({127,157,191,283} : Finset ℕ) ({2,3,5,7} : Finset ℕ)
      0 2 267 (fun q : ℕ => if q=127 then 2152 else if q=157 then 2152 else if q=191 then 2152 else if q=283 then 2152 else 2)
    all_goals decide +kernel
  have n156 (inc : ({5,71,79,127,157,191,283} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,53,59,67,83,257,331,661,8191} : Finset ℕ)) : False := by
    by_cases hQ : 313∈Q
    · apply n157 ?_ ban
      rw [show ({5,71,79,127,157,191,283,313} : Finset ℕ)=insert 313 ({5,71,79,127,157,191,283} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n162 inc
      rw [show ({3,7,11,17,19,23,29,31,43,47,53,59,67,83,257,313,331,661,8191} : Finset ℕ)=insert 313 ({3,7,11,17,19,23,29,31,43,47,53,59,67,83,257,331,661,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n163 (inc : ({5,71,79,127,157,191} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,53,59,67,83,257,283,331,661,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({71,127,157,191} : Finset ℕ) ({2,3,5,7,11,17} : Finset ℕ)
      0 2 137 (fun q : ℕ => if q=71 then 7008 else if q=127 then 7008 else if q=157 then 313 else if q=191 then 7008 else 2)
    all_goals decide +kernel
  by_cases hQ : 283∈Q
  · apply n156 ?_ ban
    rw [show ({5,71,79,127,157,191,283} : Finset ℕ)=insert 283 ({5,71,79,127,157,191} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n163 inc
    rw [show ({3,7,11,17,19,23,29,31,43,47,53,59,67,83,257,283,331,661,8191} : Finset ℕ)=insert 283 ({3,7,11,17,19,23,29,31,43,47,53,59,67,83,257,331,661,8191} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n152 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤4) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (81/64-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤81/64+1/(2:ℚ)^50))) (inc : ({5,71,79} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,53,59,67,83,257,331,661,8191} : Finset ℕ)) : False := by
  have n154 (inc : ({5,71,79,127,157} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,53,59,67,83,257,331,661,8191} : Finset ℕ)) : False := by
    by_cases hQ : 191∈Q
    · apply n155 h ?_ ban
      rw [show ({5,71,79,127,157,191} : Finset ℕ)=insert 191 ({5,71,79,127,157} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n164 h inc
      rw [show ({3,7,11,17,19,23,29,31,43,47,53,59,67,83,191,257,331,661,8191} : Finset ℕ)=insert 191 ({3,7,11,17,19,23,29,31,43,47,53,59,67,83,257,331,661,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n177 (inc : ({5,71,79,127} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,53,59,67,83,157,257,331,661,8191} : Finset ℕ)) : False := by
    by_cases hQ : 191∈Q
    · apply n178 h ?_ ban
      rw [show ({5,71,79,127,191} : Finset ℕ)=insert 191 ({5,71,79,127} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n179 h inc
      rw [show ({3,7,11,17,19,23,29,31,43,47,53,59,67,83,157,191,257,331,661,8191} : Finset ℕ)=insert 191 ({3,7,11,17,19,23,29,31,43,47,53,59,67,83,157,257,331,661,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n153 (inc : ({5,71,79,127} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,53,59,67,83,257,331,661,8191} : Finset ℕ)) : False := by
    by_cases hQ : 157∈Q
    · apply n154 ?_ ban
      rw [show ({5,71,79,127,157} : Finset ℕ)=insert 157 ({5,71,79,127} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n177 inc
      rw [show ({3,7,11,17,19,23,29,31,43,47,53,59,67,83,157,257,331,661,8191} : Finset ℕ)=insert 157 ({3,7,11,17,19,23,29,31,43,47,53,59,67,83,257,331,661,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n181 (inc : ({5,71,79,157} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,53,59,67,83,127,257,331,661,8191} : Finset ℕ)) : False := by
    by_cases hQ : 191∈Q
    · apply n182 h ?_ ban
      rw [show ({5,71,79,157,191} : Finset ℕ)=insert 191 ({5,71,79,157} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n183 h inc
      rw [show ({3,7,11,17,19,23,29,31,43,47,53,59,67,83,127,191,257,331,661,8191} : Finset ℕ)=insert 191 ({3,7,11,17,19,23,29,31,43,47,53,59,67,83,127,257,331,661,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n184 (inc : ({5,71,79} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,53,59,67,83,127,157,257,331,661,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({71,79} : Finset ℕ) ({2,3,5} : Finset ℕ)
      1 191 36 (fun q : ℕ => if q=71 then 248 else if q=79 then 248 else 2)
    all_goals decide +kernel
  have n180 (inc : ({5,71,79} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,53,59,67,83,127,257,331,661,8191} : Finset ℕ)) : False := by
    by_cases hQ : 157∈Q
    · apply n181 ?_ ban
      rw [show ({5,71,79,157} : Finset ℕ)=insert 157 ({5,71,79} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n184 inc
      rw [show ({3,7,11,17,19,23,29,31,43,47,53,59,67,83,127,157,257,331,661,8191} : Finset ℕ)=insert 157 ({3,7,11,17,19,23,29,31,43,47,53,59,67,83,127,257,331,661,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  by_cases hQ : 127∈Q
  · apply n153 ?_ ban
    rw [show ({5,71,79,127} : Finset ℕ)=insert 127 ({5,71,79} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n180 inc
    rw [show ({3,7,11,17,19,23,29,31,43,47,53,59,67,83,127,257,331,661,8191} : Finset ℕ)=insert 127 ({3,7,11,17,19,23,29,31,43,47,53,59,67,83,257,331,661,8191} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n149 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤4) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (81/64-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤81/64+1/(2:ℚ)^50))) (inc : ({5,59} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,53,67,71,83,127,257,331,661,8191} : Finset ℕ)) : False := by
  apply low_node h inc ban ({131071,524287} : Finset ℕ) ({59} : Finset ℕ) ({2,3,5,11} : Finset ℕ)
    2 165 26 (fun q : ℕ => if q=59 then 165 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n146 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤4) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (81/64-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤81/64+1/(2:ℚ)^50))) (inc : ({5,59,127} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,53,67,71,83,257,331,661,8191} : Finset ℕ)) : False := by
  have n147 (inc : ({5,59,127,191} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,53,67,71,83,257,331,661,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({59,127,191} : Finset ℕ) ({2,3,5,11} : Finset ℕ)
      1 343 42 (fun q : ℕ => if q=59 then 343 else if q=127 then 343 else if q=191 then 343 else 2)
    all_goals decide +kernel
  have n148 (inc : ({5,59,127} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,53,67,71,83,191,257,331,661,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({59,127} : Finset ℕ) ({2,3,5,11} : Finset ℕ)
      2 280 34 (fun q : ℕ => if q=59 then 280 else if q=127 then 280 else 2)
    all_goals decide +kernel
  by_cases hQ : 191∈Q
  · apply n147 ?_ ban
    rw [show ({5,59,127,191} : Finset ℕ)=insert 191 ({5,59,127} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n148 inc
    rw [show ({3,7,11,17,19,23,29,31,43,47,53,67,71,83,191,257,331,661,8191} : Finset ℕ)=insert 191 ({3,7,11,17,19,23,29,31,43,47,53,67,71,83,257,331,661,8191} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n144 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤4) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (81/64-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤81/64+1/(2:ℚ)^50))) (inc : ({5,59,71} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,53,67,83,127,257,331,661,8191} : Finset ℕ)) : False := by
  apply low_node h inc ban ({131071,524287} : Finset ℕ) ({59,71} : Finset ℕ) ({2,3} : Finset ℕ)
    0 2 44 (fun q : ℕ => if q=59 then 179 else if q=71 then 179 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n143 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤4) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (81/64-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤81/64+1/(2:ℚ)^50))) (inc : ({5,59,71,127} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,53,67,83,257,331,661,8191} : Finset ℕ)) : False := by
  apply low_node h inc ban ({131071,524287} : Finset ℕ) ({59,71,127} : Finset ℕ) ({2,3,5,11} : Finset ℕ)
    0 2 67 (fun q : ℕ => if q=59 then 532 else if q=71 then 283 else if q=127 then 532 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n140 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤4) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (81/64-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤81/64+1/(2:ℚ)^50))) (inc : ({5} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,53,67,83,257,331,661,8191} : Finset ℕ)) : False := by
  have n142 (inc : ({5,59,71} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,53,67,83,257,331,661,8191} : Finset ℕ)) : False := by
    by_cases hQ : 127∈Q
    · apply n143 h ?_ ban
      rw [show ({5,59,71,127} : Finset ℕ)=insert 127 ({5,59,71} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n144 h inc
      rw [show ({3,7,11,17,19,23,29,31,43,47,53,67,83,127,257,331,661,8191} : Finset ℕ)=insert 127 ({3,7,11,17,19,23,29,31,43,47,53,67,83,257,331,661,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n145 (inc : ({5,59} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,53,67,71,83,257,331,661,8191} : Finset ℕ)) : False := by
    by_cases hQ : 127∈Q
    · apply n146 h ?_ ban
      rw [show ({5,59,127} : Finset ℕ)=insert 127 ({5,59} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n149 h inc
      rw [show ({3,7,11,17,19,23,29,31,43,47,53,67,71,83,127,257,331,661,8191} : Finset ℕ)=insert 127 ({3,7,11,17,19,23,29,31,43,47,53,67,71,83,257,331,661,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n141 (inc : ({5,59} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,53,67,83,257,331,661,8191} : Finset ℕ)) : False := by
    by_cases hQ : 71∈Q
    · apply n142 ?_ ban
      rw [show ({5,59,71} : Finset ℕ)=insert 71 ({5,59} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n145 inc
      rw [show ({3,7,11,17,19,23,29,31,43,47,53,67,71,83,257,331,661,8191} : Finset ℕ)=insert 71 ({3,7,11,17,19,23,29,31,43,47,53,67,83,257,331,661,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n151 (inc : ({5,71} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,53,59,67,83,257,331,661,8191} : Finset ℕ)) : False := by
    by_cases hQ : 79∈Q
    · apply n152 h ?_ ban
      rw [show ({5,71,79} : Finset ℕ)=insert 79 ({5,71} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n185 h inc
      rw [show ({3,7,11,17,19,23,29,31,43,47,53,59,67,79,83,257,331,661,8191} : Finset ℕ)=insert 79 ({3,7,11,17,19,23,29,31,43,47,53,59,67,83,257,331,661,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n188 (inc : ({5} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,53,59,67,71,83,257,331,661,8191} : Finset ℕ)) : False := by
    by_cases hQ : 79∈Q
    · apply n189 h ?_ ban
      rw [show ({5,79} : Finset ℕ)=insert 79 ({5} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n204 h inc
      rw [show ({3,7,11,17,19,23,29,31,43,47,53,59,67,71,79,83,257,331,661,8191} : Finset ℕ)=insert 79 ({3,7,11,17,19,23,29,31,43,47,53,59,67,71,83,257,331,661,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n150 (inc : ({5} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,53,59,67,83,257,331,661,8191} : Finset ℕ)) : False := by
    by_cases hQ : 71∈Q
    · apply n151 ?_ ban
      rw [show ({5,71} : Finset ℕ)=insert 71 ({5} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n188 inc
      rw [show ({3,7,11,17,19,23,29,31,43,47,53,59,67,71,83,257,331,661,8191} : Finset ℕ)=insert 71 ({3,7,11,17,19,23,29,31,43,47,53,59,67,83,257,331,661,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  by_cases hQ : 59∈Q
  · apply n141 ?_ ban
    rw [show ({5,59} : Finset ℕ)=insert 59 ({5} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n150 inc
    rw [show ({3,7,11,17,19,23,29,31,43,47,53,59,67,83,257,331,661,8191} : Finset ℕ)=insert 59 ({3,7,11,17,19,23,29,31,43,47,53,67,83,257,331,661,8191} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n138 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤4) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (81/64-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤81/64+1/(2:ℚ)^50))) (inc : ({5,53,79} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,67,83,127,157,257,331,661,8191} : Finset ℕ)) : False := by
  apply low_node h inc ban ({131071,524287} : Finset ℕ) ({53,79} : Finset ℕ) ({2,3} : Finset ℕ)
    0 2 45 (fun q : ℕ => if q=53 then 183 else if q=79 then 183 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n133 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤4) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (81/64-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤81/64+1/(2:ℚ)^50))) (inc : ({5,53,79,157} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,67,83,127,257,331,661,8191} : Finset ℕ)) : False := by
  have n135 (inc : ({5,53,79,157,211,313} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,67,83,127,257,331,661,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({211,313} : Finset ℕ) ({2,5} : Finset ℕ)
      0 2 129 (fun q : ℕ => if q=211 then 421 else if q=313 then 682 else 2)
    all_goals decide +kernel
  have n136 (inc : ({5,53,79,157,211} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,67,83,127,257,313,331,661,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({157,211} : Finset ℕ) ({2} : Finset ℕ)
      0 2 91 (fun q : ℕ => if q=157 then 368 else if q=211 then 368 else 2)
    all_goals decide +kernel
  have n134 (inc : ({5,53,79,157,211} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,67,83,127,257,331,661,8191} : Finset ℕ)) : False := by
    by_cases hQ : 313∈Q
    · apply n135 ?_ ban
      rw [show ({5,53,79,157,211,313} : Finset ℕ)=insert 313 ({5,53,79,157,211} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n136 inc
      rw [show ({3,7,11,17,19,23,29,31,43,47,67,83,127,257,313,331,661,8191} : Finset ℕ)=insert 313 ({3,7,11,17,19,23,29,31,43,47,67,83,127,257,331,661,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n137 (inc : ({5,53,79,157} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,67,83,127,211,257,331,661,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({53,157} : Finset ℕ) ({2,3} : Finset ℕ)
      0 2 63 (fun q : ℕ => if q=53 then 257 else if q=157 then 257 else 2)
    all_goals decide +kernel
  by_cases hQ : 211∈Q
  · apply n134 ?_ ban
    rw [show ({5,53,79,157,211} : Finset ℕ)=insert 211 ({5,53,79,157} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n137 inc
    rw [show ({3,7,11,17,19,23,29,31,43,47,67,83,127,211,257,331,661,8191} : Finset ℕ)=insert 211 ({3,7,11,17,19,23,29,31,43,47,67,83,127,257,331,661,8191} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n131 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤4) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (81/64-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤81/64+1/(2:ℚ)^50))) (inc : ({5,53,79,127} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,67,83,157,257,331,661,8191} : Finset ℕ)) : False := by
  apply low_node h inc ban ({131071,524287} : Finset ℕ) ({53,79,127} : Finset ℕ) ({2,3,5,11} : Finset ℕ)
    0 2 70 (fun q : ℕ => if q=53 then 211 else if q=79 then 631 else if q=127 then 1368 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n126 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤4) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (81/64-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤81/64+1/(2:ℚ)^50))) (inc : ({5,53,79,127,157} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,67,83,257,331,661,8191} : Finset ℕ)) : False := by
  have n128 (inc : ({5,53,79,127,157,211,421} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,67,83,257,331,661,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({127,157,421} : Finset ℕ) ({3,7,17,19} : Finset ℕ)
      0 2 1468 (fun q : ℕ => if q=127 then 15191 else if q=157 then 5023 else if q=421 then 15191 else 2)
    all_goals decide +kernel
  have n129 (inc : ({5,53,79,127,157,211} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,67,83,257,331,421,661,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({127,157,211} : Finset ℕ) ({3,5,7} : Finset ℕ)
      0 2 327 (fun q : ℕ => if q=127 then 1978 else if q=157 then 1978 else if q=211 then 1978 else 2)
    all_goals decide +kernel
  have n127 (inc : ({5,53,79,127,157,211} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,67,83,257,331,661,8191} : Finset ℕ)) : False := by
    by_cases hQ : 421∈Q
    · apply n128 ?_ ban
      rw [show ({5,53,79,127,157,211,421} : Finset ℕ)=insert 421 ({5,53,79,127,157,211} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n129 inc
      rw [show ({3,7,11,17,19,23,29,31,43,47,67,83,257,331,421,661,8191} : Finset ℕ)=insert 421 ({3,7,11,17,19,23,29,31,43,47,67,83,257,331,661,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n130 (inc : ({5,53,79,127,157} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,67,83,211,257,331,661,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({53,127,157} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
      0 2 128 (fun q : ℕ => if q=53 then 2915 else if q=127 then 2915 else if q=157 then 313 else 2)
    all_goals decide +kernel
  by_cases hQ : 211∈Q
  · apply n127 ?_ ban
    rw [show ({5,53,79,127,157,211} : Finset ℕ)=insert 211 ({5,53,79,127,157} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n130 inc
    rw [show ({3,7,11,17,19,23,29,31,43,47,67,83,211,257,331,661,8191} : Finset ℕ)=insert 211 ({3,7,11,17,19,23,29,31,43,47,67,83,257,331,661,8191} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n123 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤4) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (81/64-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤81/64+1/(2:ℚ)^50))) (inc : ({5,53} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,67,83,257,331,661,8191} : Finset ℕ)) : False := by
  have n125 (inc : ({5,53,79,127} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,67,83,257,331,661,8191} : Finset ℕ)) : False := by
    by_cases hQ : 157∈Q
    · apply n126 h ?_ ban
      rw [show ({5,53,79,127,157} : Finset ℕ)=insert 157 ({5,53,79,127} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n131 h inc
      rw [show ({3,7,11,17,19,23,29,31,43,47,67,83,157,257,331,661,8191} : Finset ℕ)=insert 157 ({3,7,11,17,19,23,29,31,43,47,67,83,257,331,661,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n132 (inc : ({5,53,79} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,67,83,127,257,331,661,8191} : Finset ℕ)) : False := by
    by_cases hQ : 157∈Q
    · apply n133 h ?_ ban
      rw [show ({5,53,79,157} : Finset ℕ)=insert 157 ({5,53,79} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n138 h inc
      rw [show ({3,7,11,17,19,23,29,31,43,47,67,83,127,157,257,331,661,8191} : Finset ℕ)=insert 157 ({3,7,11,17,19,23,29,31,43,47,67,83,127,257,331,661,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n124 (inc : ({5,53,79} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,67,83,257,331,661,8191} : Finset ℕ)) : False := by
    by_cases hQ : 127∈Q
    · apply n125 ?_ ban
      rw [show ({5,53,79,127} : Finset ℕ)=insert 127 ({5,53,79} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n132 inc
      rw [show ({3,7,11,17,19,23,29,31,43,47,67,83,127,257,331,661,8191} : Finset ℕ)=insert 127 ({3,7,11,17,19,23,29,31,43,47,67,83,257,331,661,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n139 (inc : ({5,53} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,67,79,83,257,331,661,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,131071,524287} : Finset ℕ) ({5,53} : Finset ℕ) ({2,3} : Finset ℕ)
      0 2 28 (fun q : ℕ => if q=5 then 215 else if q=53 then 211 else 2)
    all_goals decide +kernel
  by_cases hQ : 79∈Q
  · apply n124 ?_ ban
    rw [show ({5,53,79} : Finset ℕ)=insert 79 ({5,53} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n139 inc
    rw [show ({3,7,11,17,19,23,29,31,43,47,67,79,83,257,331,661,8191} : Finset ℕ)=insert 79 ({3,7,11,17,19,23,29,31,43,47,67,83,257,331,661,8191} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n121 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤4) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (81/64-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤81/64+1/(2:ℚ)^50))) (inc : ({5,29} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,31,43,47,67,71,83,127,173,191,257,331,661,8191} : Finset ℕ)) : False := by
  apply low_node h inc ban ({131071,524287} : Finset ℕ) ({29} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
    2 311 51 (fun q : ℕ => if q=29 then 311 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n120 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤4) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (81/64-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤81/64+1/(2:ℚ)^50))) (inc : ({5,29,191} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,31,43,47,67,71,83,127,173,257,331,661,8191} : Finset ℕ)) : False := by
  apply low_node h inc ban ({131071,524287} : Finset ℕ) ({29,191} : Finset ℕ) ({2,3,5} : Finset ℕ)
    1 383 70 (fun q : ℕ => if q=29 then 347 else if q=191 then 642 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n110 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤4) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (81/64-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤81/64+1/(2:ℚ)^50))) (inc : ({5,29,127} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,31,43,47,67,71,83,173,191,257,331,661,8191} : Finset ℕ)) : False := by
  have n112 (inc : ({5,29,127,347,383} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,31,43,47,67,71,83,173,191,257,331,661,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({127,347,383} : Finset ℕ) ({2,3,11} : Finset ℕ)
      0 2 165 (fun q : ℕ => if q=127 then 1001 else if q=347 then 1001 else if q=383 then 1001 else 2)
    all_goals decide +kernel
  have n113 (inc : ({5,29,127,347} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,31,43,47,67,71,83,173,191,257,331,383,661,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({127,347} : Finset ℕ) ({2,3,11} : Finset ℕ)
      1 698 115 (fun q : ℕ => if q=127 then 698 else if q=347 then 698 else 2)
    all_goals decide +kernel
  have n111 (inc : ({5,29,127,347} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,31,43,47,67,71,83,173,191,257,331,661,8191} : Finset ℕ)) : False := by
    by_cases hQ : 383∈Q
    · apply n112 ?_ ban
      rw [show ({5,29,127,347,383} : Finset ℕ)=insert 383 ({5,29,127,347} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n113 inc
      rw [show ({3,7,11,17,19,23,31,43,47,67,71,83,173,191,257,331,383,661,8191} : Finset ℕ)=insert 383 ({3,7,11,17,19,23,31,43,47,67,71,83,173,191,257,331,661,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n115 (inc : ({5,29,127,383} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,31,43,47,67,71,83,173,191,257,331,347,661,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({29,127,383} : Finset ℕ) ({2,3,5,11,13,37} : Finset ℕ)
      1 3231 111 (fun q : ℕ => if q=29 then 463 else if q=127 then 761 else if q=383 then 1531 else 2)
    all_goals decide +kernel
  have n116 (inc : ({5,29,127} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,31,43,47,67,71,83,173,191,257,331,347,383,661,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({29,127} : Finset ℕ) ({2,3,5,7,11,13} : Finset ℕ)
      2 883 86 (fun q : ℕ => if q=29 then 463 else if q=127 then 761 else 2)
    all_goals decide +kernel
  have n114 (inc : ({5,29,127} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,31,43,47,67,71,83,173,191,257,331,347,661,8191} : Finset ℕ)) : False := by
    by_cases hQ : 383∈Q
    · apply n115 ?_ ban
      rw [show ({5,29,127,383} : Finset ℕ)=insert 383 ({5,29,127} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n116 inc
      rw [show ({3,7,11,17,19,23,31,43,47,67,71,83,173,191,257,331,347,383,661,8191} : Finset ℕ)=insert 383 ({3,7,11,17,19,23,31,43,47,67,71,83,173,191,257,331,347,661,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  by_cases hQ : 347∈Q
  · apply n111 ?_ ban
    rw [show ({5,29,127,347} : Finset ℕ)=insert 347 ({5,29,127} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n114 inc
    rw [show ({3,7,11,17,19,23,31,43,47,67,71,83,173,191,257,331,347,661,8191} : Finset ℕ)=insert 347 ({3,7,11,17,19,23,31,43,47,67,71,83,173,191,257,331,661,8191} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n109 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤4) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (81/64-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤81/64+1/(2:ℚ)^50))) (inc : ({5,29,127,191} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,31,43,47,67,71,83,173,257,331,347,383,463,661,8191} : Finset ℕ)) : False := by
  apply low_node h inc ban ({131071,524287} : Finset ℕ) ({29,127,191} : Finset ℕ) ({2,3,5,7,11,13} : Finset ℕ)
    1 1653 158 (fun q : ℕ => if q=29 then 1653 else if q=127 then 761 else if q=191 then 1653 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n106 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤4) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (81/64-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤81/64+1/(2:ℚ)^50))) (inc : ({5,29,127,191,463} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,31,43,47,67,71,83,173,257,331,347,383,661,8191} : Finset ℕ)) : False := by
  have n107 (inc : ({5,29,127,191,463,761} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,31,43,47,67,71,83,173,257,331,347,383,661,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({191,463,761} : Finset ℕ) ({2,3,5,7} : Finset ℕ)
      0 2 355 (fun q : ℕ => if q=191 then 2153 else if q=463 then 2153 else if q=761 then 2153 else 2)
    all_goals decide +kernel
  have n108 (inc : ({5,29,127,191,463} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,31,43,47,67,71,83,173,257,331,347,383,661,761,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({127,191,463} : Finset ℕ) ({2,3,5,7,11,13} : Finset ℕ)
      1 2153 242 (fun q : ℕ => if q=127 then 1523 else if q=191 then 2153 else if q=463 then 2153 else 2)
    all_goals decide +kernel
  by_cases hQ : 761∈Q
  · apply n107 ?_ ban
    rw [show ({5,29,127,191,463,761} : Finset ℕ)=insert 761 ({5,29,127,191,463} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n108 inc
    rw [show ({3,7,11,17,19,23,31,43,47,67,71,83,173,257,331,347,383,661,761,8191} : Finset ℕ)=insert 761 ({3,7,11,17,19,23,31,43,47,67,71,83,173,257,331,347,383,661,8191} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n104 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤4) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (81/64-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤81/64+1/(2:ℚ)^50))) (inc : ({5,29,127,191,383} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,31,43,47,67,71,83,173,257,331,347,463,661,8191} : Finset ℕ)) : False := by
  apply low_node h inc ban ({131071,524287} : Finset ℕ) ({29,127,191,383} : Finset ℕ) ({2,3,5,7} : Finset ℕ)
    0 2 271 (fun q : ℕ => if q=29 then 2559 else if q=127 then 2559 else if q=191 then 2559 else if q=383 then 1531 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n103 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤4) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (81/64-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤81/64+1/(2:ℚ)^50))) (inc : ({5,29,127,191,383,463} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,31,43,47,67,71,83,173,257,331,347,661,8191} : Finset ℕ)) : False := by
  apply low_node h inc ban ({131071,524287} : Finset ℕ) ({127,191,383,463} : Finset ℕ) ({2,3,5,7,17} : Finset ℕ)
    0 2 660 (fun q : ℕ => if q=127 then 32024 else if q=191 then 32024 else if q=383 then 1531 else if q=463 then 32024 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n99 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤4) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (81/64-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤81/64+1/(2:ℚ)^50))) (inc : ({5,29,127,191} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,31,43,47,67,71,83,173,257,331,661,8191} : Finset ℕ)) : False := by
  have n100 (inc : ({5,29,127,191,347} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,31,43,47,67,71,83,173,257,331,661,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({127,191,347} : Finset ℕ) ({2,3,5,7,19} : Finset ℕ)
      0 2 293 (fun q : ℕ => if q=127 then 1775 else if q=191 then 1775 else if q=347 then 1775 else 2)
    all_goals decide +kernel
  have n102 (inc : ({5,29,127,191,383} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,31,43,47,67,71,83,173,257,331,347,661,8191} : Finset ℕ)) : False := by
    by_cases hQ : 463∈Q
    · apply n103 h ?_ ban
      rw [show ({5,29,127,191,383,463} : Finset ℕ)=insert 463 ({5,29,127,191,383} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n104 h inc
      rw [show ({3,7,11,17,19,23,31,43,47,67,71,83,173,257,331,347,463,661,8191} : Finset ℕ)=insert 463 ({3,7,11,17,19,23,31,43,47,67,71,83,173,257,331,347,661,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n105 (inc : ({5,29,127,191} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,31,43,47,67,71,83,173,257,331,347,383,661,8191} : Finset ℕ)) : False := by
    by_cases hQ : 463∈Q
    · apply n106 h ?_ ban
      rw [show ({5,29,127,191,463} : Finset ℕ)=insert 463 ({5,29,127,191} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n109 h inc
      rw [show ({3,7,11,17,19,23,31,43,47,67,71,83,173,257,331,347,383,463,661,8191} : Finset ℕ)=insert 463 ({3,7,11,17,19,23,31,43,47,67,71,83,173,257,331,347,383,661,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n101 (inc : ({5,29,127,191} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,31,43,47,67,71,83,173,257,331,347,661,8191} : Finset ℕ)) : False := by
    by_cases hQ : 383∈Q
    · apply n102 ?_ ban
      rw [show ({5,29,127,191,383} : Finset ℕ)=insert 383 ({5,29,127,191} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n105 inc
      rw [show ({3,7,11,17,19,23,31,43,47,67,71,83,173,257,331,347,383,661,8191} : Finset ℕ)=insert 383 ({3,7,11,17,19,23,31,43,47,67,71,83,173,257,331,347,661,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  by_cases hQ : 347∈Q
  · apply n100 ?_ ban
    rw [show ({5,29,127,191,347} : Finset ℕ)=insert 347 ({5,29,127,191} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n101 inc
    rw [show ({3,7,11,17,19,23,31,43,47,67,71,83,173,257,331,347,661,8191} : Finset ℕ)=insert 347 ({3,7,11,17,19,23,31,43,47,67,71,83,173,257,331,661,8191} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n96 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤4) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (81/64-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤81/64+1/(2:ℚ)^50))) (inc : ({5,29,127,173,691} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,31,43,47,67,71,83,191,257,331,383,661,761,8191} : Finset ℕ)) : False := by
  apply low_node h inc ban ({131071,524287} : Finset ℕ) ({127,691} : Finset ℕ) ({2,3,5,11,13} : Finset ℕ)
    1 1418 232 (fun q : ℕ => if q=127 then 1418 else if q=691 then 1381 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n95 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤4) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (81/64-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤81/64+1/(2:ℚ)^50))) (inc : ({5,29,127,173,691,761} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,31,43,47,67,71,83,191,257,331,383,661,8191} : Finset ℕ)) : False := by
  apply low_node h inc ban ({131071,524287} : Finset ℕ) ({691,761} : Finset ℕ) ({2} : Finset ℕ)
    0 2 335 (fun q : ℕ => if q=691 then 1353 else if q=761 then 1353 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n89 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤4) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (81/64-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤81/64+1/(2:ℚ)^50))) (inc : ({5,29,127,173,383,691,1531,3061} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,31,43,47,67,71,83,191,257,331,661,1381,5527,8191} : Finset ℕ)) : False := by
  apply low_node h inc ban ({131071,524287} : Finset ℕ) ({127,691,3061} : Finset ℕ) ({2,3,17} : Finset ℕ)
    0 2 1422 (fun q : ℕ => if q=127 then 11206 else if q=691 then 11206 else if q=3061 then 6121 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n88 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤4) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (81/64-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤81/64+1/(2:ℚ)^50))) (inc : ({5,29,127,173,383,691,1531,3061,5527} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,31,43,47,67,71,83,191,257,331,661,1381,8191} : Finset ℕ)) : False := by
  apply low_node h inc ban ({131071,524287} : Finset ℕ) ({127,3061,5527} : Finset ℕ) ({2,3,5,7,17} : Finset ℕ)
    0 2 1915 (fun q : ℕ => if q=127 then 22721 else if q=3061 then 6121 else if q=5527 then 22721 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n85 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤4) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (81/64-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤81/64+1/(2:ℚ)^50))) (inc : ({5,29,127,173,383,691} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,31,43,47,67,71,83,191,257,331,661,1381,8191} : Finset ℕ)) : False := by
  have n87 (inc : ({5,29,127,173,383,691,1531,3061} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,31,43,47,67,71,83,191,257,331,661,1381,8191} : Finset ℕ)) : False := by
    by_cases hQ : 5527∈Q
    · apply n88 h ?_ ban
      rw [show ({5,29,127,173,383,691,1531,3061,5527} : Finset ℕ)=insert 5527 ({5,29,127,173,383,691,1531,3061} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n89 h inc
      rw [show ({3,7,11,17,19,23,31,43,47,67,71,83,191,257,331,661,1381,5527,8191} : Finset ℕ)=insert 5527 ({3,7,11,17,19,23,31,43,47,67,71,83,191,257,331,661,1381,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n90 (inc : ({5,29,127,173,383,691,1531} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,31,43,47,67,71,83,191,257,331,661,1381,3061,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({127,691,1531} : Finset ℕ) ({2,3,5,17} : Finset ℕ)
      0 2 970 (fun q : ℕ => if q=127 then 6169 else if q=691 then 5527 else if q=1531 then 6169 else 2)
    all_goals decide +kernel
  have n86 (inc : ({5,29,127,173,383,691,1531} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,31,43,47,67,71,83,191,257,331,661,1381,8191} : Finset ℕ)) : False := by
    by_cases hQ : 3061∈Q
    · apply n87 ?_ ban
      rw [show ({5,29,127,173,383,691,1531,3061} : Finset ℕ)=insert 3061 ({5,29,127,173,383,691,1531} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n90 inc
      rw [show ({3,7,11,17,19,23,31,43,47,67,71,83,191,257,331,661,1381,3061,8191} : Finset ℕ)=insert 3061 ({3,7,11,17,19,23,31,43,47,67,71,83,191,257,331,661,1381,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n91 (inc : ({5,29,127,173,383,691} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,31,43,47,67,71,83,191,257,331,661,1381,1531,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({127,383,691} : Finset ℕ) ({2,3,5} : Finset ℕ)
      0 2 593 (fun q : ℕ => if q=127 then 3608 else if q=383 then 3608 else if q=691 then 3608 else 2)
    all_goals decide +kernel
  by_cases hQ : 1531∈Q
  · apply n86 ?_ ban
    rw [show ({5,29,127,173,383,691,1531} : Finset ℕ)=insert 1531 ({5,29,127,173,383,691} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n91 inc
    rw [show ({3,7,11,17,19,23,31,43,47,67,71,83,191,257,331,661,1381,1531,8191} : Finset ℕ)=insert 1531 ({3,7,11,17,19,23,31,43,47,67,71,83,191,257,331,661,1381,8191} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n82 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤4) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (81/64-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤81/64+1/(2:ℚ)^50))) (inc : ({5,29,127,173,383,691,1381} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,31,43,47,67,71,83,191,257,331,661,8191} : Finset ℕ)) : False := by
  have n83 (inc : ({5,29,127,173,383,691,1381,1531} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,31,43,47,67,71,83,191,257,331,661,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({127,1381,1531} : Finset ℕ) ({3,5,17,37} : Finset ℕ)
      0 2 3271 (fun q : ℕ => if q=127 then 37932 else if q=1381 then 11047 else if q=1531 then 37932 else 2)
    all_goals decide +kernel
  have n84 (inc : ({5,29,127,173,383,691,1381} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,31,43,47,67,71,83,191,257,331,661,1531,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({127,383,1381} : Finset ℕ) ({2,3,11,17} : Finset ℕ)
      0 2 1042 (fun q : ℕ => if q=127 then 6387 else if q=383 then 6387 else if q=1381 then 6387 else 2)
    all_goals decide +kernel
  by_cases hQ : 1531∈Q
  · apply n83 ?_ ban
    rw [show ({5,29,127,173,383,691,1381,1531} : Finset ℕ)=insert 1531 ({5,29,127,173,383,691,1381} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n84 inc
    rw [show ({3,7,11,17,19,23,31,43,47,67,71,83,191,257,331,661,1531,8191} : Finset ℕ)=insert 1531 ({3,7,11,17,19,23,31,43,47,67,71,83,191,257,331,661,8191} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n79 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤4) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (81/64-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤81/64+1/(2:ℚ)^50))) (inc : ({5,29,127,173} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,31,43,47,67,71,83,191,257,331,661,8191} : Finset ℕ)) : False := by
  have n81 (inc : ({5,29,127,173,383,691} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,31,43,47,67,71,83,191,257,331,661,8191} : Finset ℕ)) : False := by
    by_cases hQ : 1381∈Q
    · apply n82 h ?_ ban
      rw [show ({5,29,127,173,383,691,1381} : Finset ℕ)=insert 1381 ({5,29,127,173,383,691} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n85 h inc
      rw [show ({3,7,11,17,19,23,31,43,47,67,71,83,191,257,331,661,1381,8191} : Finset ℕ)=insert 1381 ({3,7,11,17,19,23,31,43,47,67,71,83,191,257,331,661,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n92 (inc : ({5,29,127,173,383} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,31,43,47,67,71,83,191,257,331,661,691,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({127,173,383} : Finset ℕ) ({2,3,5} : Finset ℕ)
      0 2 319 (fun q : ℕ => if q=127 then 2219 else if q=173 then 2219 else if q=383 then 1531 else 2)
    all_goals decide +kernel
  have n80 (inc : ({5,29,127,173,383} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,31,43,47,67,71,83,191,257,331,661,8191} : Finset ℕ)) : False := by
    by_cases hQ : 691∈Q
    · apply n81 ?_ ban
      rw [show ({5,29,127,173,383,691} : Finset ℕ)=insert 691 ({5,29,127,173,383} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n92 inc
      rw [show ({3,7,11,17,19,23,31,43,47,67,71,83,191,257,331,661,691,8191} : Finset ℕ)=insert 691 ({3,7,11,17,19,23,31,43,47,67,71,83,191,257,331,661,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n94 (inc : ({5,29,127,173,691} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,31,43,47,67,71,83,191,257,331,383,661,8191} : Finset ℕ)) : False := by
    by_cases hQ : 761∈Q
    · apply n95 h ?_ ban
      rw [show ({5,29,127,173,691,761} : Finset ℕ)=insert 761 ({5,29,127,173,691} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n96 h inc
      rw [show ({3,7,11,17,19,23,31,43,47,67,71,83,191,257,331,383,661,761,8191} : Finset ℕ)=insert 761 ({3,7,11,17,19,23,31,43,47,67,71,83,191,257,331,383,661,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n97 (inc : ({5,29,127,173} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,31,43,47,67,71,83,191,257,331,383,661,691,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({127,173} : Finset ℕ) ({2,3,11,13,17} : Finset ℕ)
      1 1295 173 (fun q : ℕ => if q=127 then 761 else if q=173 then 1295 else 2)
    all_goals decide +kernel
  have n93 (inc : ({5,29,127,173} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,31,43,47,67,71,83,191,257,331,383,661,8191} : Finset ℕ)) : False := by
    by_cases hQ : 691∈Q
    · apply n94 ?_ ban
      rw [show ({5,29,127,173,691} : Finset ℕ)=insert 691 ({5,29,127,173} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n97 inc
      rw [show ({3,7,11,17,19,23,31,43,47,67,71,83,191,257,331,383,661,691,8191} : Finset ℕ)=insert 691 ({3,7,11,17,19,23,31,43,47,67,71,83,191,257,331,383,661,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  by_cases hQ : 383∈Q
  · apply n80 ?_ ban
    rw [show ({5,29,127,173,383} : Finset ℕ)=insert 383 ({5,29,127,173} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n93 inc
    rw [show ({3,7,11,17,19,23,31,43,47,67,71,83,191,257,331,383,661,8191} : Finset ℕ)=insert 383 ({3,7,11,17,19,23,31,43,47,67,71,83,191,257,331,661,8191} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n76 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤4) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (81/64-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤81/64+1/(2:ℚ)^50))) (inc : ({5,29,127,173,191} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,31,43,47,67,71,83,257,331,661,8191} : Finset ℕ)) : False := by
  have n77 (inc : ({5,29,127,173,191,2767} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,31,43,47,67,71,83,257,331,661,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({127,191,2767} : Finset ℕ) ({2,3,5,17} : Finset ℕ)
      0 2 6544 (fun q : ℕ => if q=127 then 44871 else if q=191 then 44871 else if q=2767 then 44871 else 2)
    all_goals decide +kernel
  have n78 (inc : ({5,29,127,173,191} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,31,43,47,67,71,83,257,331,661,2767,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({127,173,191} : Finset ℕ) ({3,5,17} : Finset ℕ)
      0 2 1944 (fun q : ℕ => if q=127 then 12723 else if q=173 then 11071 else if q=191 then 12723 else 2)
    all_goals decide +kernel
  by_cases hQ : 2767∈Q
  · apply n77 ?_ ban
    rw [show ({5,29,127,173,191,2767} : Finset ℕ)=insert 2767 ({5,29,127,173,191} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n78 inc
    rw [show ({3,7,11,17,19,23,31,43,47,67,71,83,257,331,661,2767,8191} : Finset ℕ)=insert 2767 ({3,7,11,17,19,23,31,43,47,67,71,83,257,331,661,8191} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n73 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤4) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (81/64-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤81/64+1/(2:ℚ)^50))) (inc : ({5,29} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,31,43,47,67,71,83,257,331,661,8191} : Finset ℕ)) : False := by
  have n75 (inc : ({5,29,127,173} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,31,43,47,67,71,83,257,331,661,8191} : Finset ℕ)) : False := by
    by_cases hQ : 191∈Q
    · apply n76 h ?_ ban
      rw [show ({5,29,127,173,191} : Finset ℕ)=insert 191 ({5,29,127,173} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n79 h inc
      rw [show ({3,7,11,17,19,23,31,43,47,67,71,83,191,257,331,661,8191} : Finset ℕ)=insert 191 ({3,7,11,17,19,23,31,43,47,67,71,83,257,331,661,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n98 (inc : ({5,29,127} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,31,43,47,67,71,83,173,257,331,661,8191} : Finset ℕ)) : False := by
    by_cases hQ : 191∈Q
    · apply n99 h ?_ ban
      rw [show ({5,29,127,191} : Finset ℕ)=insert 191 ({5,29,127} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n110 h inc
      rw [show ({3,7,11,17,19,23,31,43,47,67,71,83,173,191,257,331,661,8191} : Finset ℕ)=insert 191 ({3,7,11,17,19,23,31,43,47,67,71,83,173,257,331,661,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n74 (inc : ({5,29,127} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,31,43,47,67,71,83,257,331,661,8191} : Finset ℕ)) : False := by
    by_cases hQ : 173∈Q
    · apply n75 ?_ ban
      rw [show ({5,29,127,173} : Finset ℕ)=insert 173 ({5,29,127} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n98 inc
      rw [show ({3,7,11,17,19,23,31,43,47,67,71,83,173,257,331,661,8191} : Finset ℕ)=insert 173 ({3,7,11,17,19,23,31,43,47,67,71,83,257,331,661,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n118 (inc : ({5,29,173} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,31,43,47,67,71,83,127,257,331,661,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({173} : Finset ℕ) ({2,3,5} : Finset ℕ)
      1 191 73 (fun q : ℕ => if q=173 then 648 else 2)
    all_goals decide +kernel
  have n119 (inc : ({5,29} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,31,43,47,67,71,83,127,173,257,331,661,8191} : Finset ℕ)) : False := by
    by_cases hQ : 191∈Q
    · apply n120 h ?_ ban
      rw [show ({5,29,191} : Finset ℕ)=insert 191 ({5,29} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n121 h inc
      rw [show ({3,7,11,17,19,23,31,43,47,67,71,83,127,173,191,257,331,661,8191} : Finset ℕ)=insert 191 ({3,7,11,17,19,23,31,43,47,67,71,83,127,173,257,331,661,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n117 (inc : ({5,29} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,31,43,47,67,71,83,127,257,331,661,8191} : Finset ℕ)) : False := by
    by_cases hQ : 173∈Q
    · apply n118 ?_ ban
      rw [show ({5,29,173} : Finset ℕ)=insert 173 ({5,29} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n119 inc
      rw [show ({3,7,11,17,19,23,31,43,47,67,71,83,127,173,257,331,661,8191} : Finset ℕ)=insert 173 ({3,7,11,17,19,23,31,43,47,67,71,83,127,257,331,661,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  by_cases hQ : 127∈Q
  · apply n74 ?_ ban
    rw [show ({5,29,127} : Finset ℕ)=insert 127 ({5,29} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n117 inc
    rw [show ({3,7,11,17,19,23,31,43,47,67,71,83,127,257,331,661,8191} : Finset ℕ)=insert 127 ({3,7,11,17,19,23,31,43,47,67,71,83,257,331,661,8191} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n70 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤4) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (81/64-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤81/64+1/(2:ℚ)^50))) (inc : ({5,29,71} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,19,23,31,43,47,67,83,257,331,661,8191} : Finset ℕ)) : False := by
  have n71 (inc : ({5,29,71,283} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,31,43,47,67,83,257,331,661,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({29,283} : Finset ℕ) ({3,5} : Finset ℕ)
      0 2 546 (fun q : ℕ => if q=29 then 2210 else if q=283 then 2210 else 2)
    all_goals decide +kernel
  have n72 (inc : ({5,29,71} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,31,43,47,67,83,257,283,331,661,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({29,71} : Finset ℕ) ({3,5} : Finset ℕ)
      0 2 186 (fun q : ℕ => if q=29 then 463 else if q=71 then 1965 else 2)
    all_goals decide +kernel
  by_cases hQ : 283∈Q
  · apply n71 ?_ ban
    rw [show ({5,29,71,283} : Finset ℕ)=insert 283 ({5,29,71} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n72 inc
    rw [show ({3,7,11,17,19,23,31,43,47,67,83,257,283,331,661,8191} : Finset ℕ)=insert 283 ({3,7,11,17,19,23,31,43,47,67,83,257,331,661,8191} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n63 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤4) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (81/64-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤81/64+1/(2:ℚ)^50))) (inc : ({5,19} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,43,47,67,83,257,331,607,661,683,863,911,1151,8191} : Finset ℕ)) : False := by
  have n64 (inc : ({5,19,1367} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,23,31,43,47,67,83,257,331,607,661,683,863,911,1151,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({1367} : Finset ℕ) ({2,3,5,37} : Finset ℕ)
      1 3331 819 (fun q : ℕ => if q=1367 then 3331 else 2)
    all_goals decide +kernel
  have n66 (inc : ({5,19,1823} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,23,31,43,47,67,83,257,331,607,661,683,863,911,1151,1367,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({1823} : Finset ℕ) ({2,3,5,7,13,37} : Finset ℕ)
      2 4337 712 (fun q : ℕ => if q=1823 then 4337 else 2)
    all_goals decide +kernel
  have n67 (inc : ({5,19} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,23,31,43,47,67,83,257,331,607,661,683,863,911,1151,1367,1823,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({19} : Finset ℕ) ({2,3,5,7,11,13,37} : Finset ℕ)
      3 4141 511 (fun q : ℕ => if q=19 then 4141 else 2)
    all_goals decide +kernel
  have n65 (inc : ({5,19} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,23,31,43,47,67,83,257,331,607,661,683,863,911,1151,1367,8191} : Finset ℕ)) : False := by
    by_cases hQ : 1823∈Q
    · apply n66 ?_ ban
      rw [show ({5,19,1823} : Finset ℕ)=insert 1823 ({5,19} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n67 inc
      rw [show ({3,7,11,17,23,31,43,47,67,83,257,331,607,661,683,863,911,1151,1367,1823,8191} : Finset ℕ)=insert 1823 ({3,7,11,17,23,31,43,47,67,83,257,331,607,661,683,863,911,1151,1367,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  by_cases hQ : 1367∈Q
  · apply n64 ?_ ban
    rw [show ({5,19,1367} : Finset ℕ)=insert 1367 ({5,19} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n65 inc
    rw [show ({3,7,11,17,23,31,43,47,67,83,257,331,607,661,683,863,911,1151,1367,8191} : Finset ℕ)=insert 1367 ({3,7,11,17,23,31,43,47,67,83,257,331,607,661,683,863,911,1151,8191} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n60 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤4) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (81/64-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤81/64+1/(2:ℚ)^50))) (inc : ({5,19,1151} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,43,47,67,83,257,331,607,661,683,863,911,8191} : Finset ℕ)) : False := by
  have n61 (inc : ({5,19,1151,1823} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,23,31,43,47,67,83,257,331,607,661,683,863,911,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({1151,1823} : Finset ℕ) ({3,23} : Finset ℕ)
      0 2 1870 (fun q : ℕ => if q=1151 then 4603 else if q=1823 then 24750 else 2)
    all_goals decide +kernel
  have n62 (inc : ({5,19,1151} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,23,31,43,47,67,83,257,331,607,661,683,863,911,1823,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({19,1151} : Finset ℕ) ({2,3,5,7,11,37} : Finset ℕ)
      1 6143 923 (fun q : ℕ => if q=19 then 6587 else if q=1151 then 4603 else 2)
    all_goals decide +kernel
  by_cases hQ : 1823∈Q
  · apply n61 ?_ ban
    rw [show ({5,19,1151,1823} : Finset ℕ)=insert 1823 ({5,19,1151} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n62 inc
    rw [show ({3,7,11,17,23,31,43,47,67,83,257,331,607,661,683,863,911,1823,8191} : Finset ℕ)=insert 1823 ({3,7,11,17,23,31,43,47,67,83,257,331,607,661,683,863,911,8191} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n58 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤4) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (81/64-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤81/64+1/(2:ℚ)^50))) (inc : ({5,19,911} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,43,47,67,83,257,331,607,661,683,863,3643,8191} : Finset ℕ)) : False := by
  apply low_node h inc ban ({131071,524287} : Finset ℕ) ({911} : Finset ℕ) ({2,3,5,7,17,37} : Finset ℕ)
    2 6143 1170 (fun q : ℕ => if q=911 then 10876 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n55 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤4) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (81/64-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤81/64+1/(2:ℚ)^50))) (inc : ({5,19,911,3643} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,43,47,67,83,257,331,607,661,683,863,8191} : Finset ℕ)) : False := by
  have n56 (inc : ({5,19,911,3643,6143} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,23,31,43,47,67,83,257,331,607,661,683,863,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({3643,6143} : Finset ℕ) ({2,3,5,11,37} : Finset ℕ)
      1 15083 2398 (fun q : ℕ => if q=3643 then 15083 else if q=6143 then 15083 else 2)
    all_goals decide +kernel
  have n57 (inc : ({5,19,911,3643} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,23,31,43,47,67,83,257,331,607,661,683,863,6143,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({3643} : Finset ℕ) ({2,5,7,17,37} : Finset ℕ)
      2 10704 1724 (fun q : ℕ => if q=3643 then 10704 else 2)
    all_goals decide +kernel
  by_cases hQ : 6143∈Q
  · apply n56 ?_ ban
    rw [show ({5,19,911,3643,6143} : Finset ℕ)=insert 6143 ({5,19,911,3643} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n57 inc
    rw [show ({3,7,11,17,23,31,43,47,67,83,257,331,607,661,683,863,6143,8191} : Finset ℕ)=insert 6143 ({3,7,11,17,23,31,43,47,67,83,257,331,607,661,683,863,8191} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n51 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤4) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (81/64-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤81/64+1/(2:ℚ)^50))) (inc : ({5,19} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,43,47,67,83,257,331,607,661,683,8191} : Finset ℕ)) : False := by
  have n52 (inc : ({5,19,863} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,23,31,43,47,67,83,257,331,607,661,683,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({19,863} : Finset ℕ) ({3,7,11} : Finset ℕ)
      0 2 1260 (fun q : ℕ => if q=19 then 5168 else if q=863 then 5168 else 2)
    all_goals decide +kernel
  have n54 (inc : ({5,19,911} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,23,31,43,47,67,83,257,331,607,661,683,863,8191} : Finset ℕ)) : False := by
    by_cases hQ : 3643∈Q
    · apply n55 h ?_ ban
      rw [show ({5,19,911,3643} : Finset ℕ)=insert 3643 ({5,19,911} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n58 h inc
      rw [show ({3,7,11,17,23,31,43,47,67,83,257,331,607,661,683,863,3643,8191} : Finset ℕ)=insert 3643 ({3,7,11,17,23,31,43,47,67,83,257,331,607,661,683,863,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n59 (inc : ({5,19} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,23,31,43,47,67,83,257,331,607,661,683,863,911,8191} : Finset ℕ)) : False := by
    by_cases hQ : 1151∈Q
    · apply n60 h ?_ ban
      rw [show ({5,19,1151} : Finset ℕ)=insert 1151 ({5,19} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n63 h inc
      rw [show ({3,7,11,17,23,31,43,47,67,83,257,331,607,661,683,863,911,1151,8191} : Finset ℕ)=insert 1151 ({3,7,11,17,23,31,43,47,67,83,257,331,607,661,683,863,911,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n53 (inc : ({5,19} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,23,31,43,47,67,83,257,331,607,661,683,863,8191} : Finset ℕ)) : False := by
    by_cases hQ : 911∈Q
    · apply n54 ?_ ban
      rw [show ({5,19,911} : Finset ℕ)=insert 911 ({5,19} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n59 inc
      rw [show ({3,7,11,17,23,31,43,47,67,83,257,331,607,661,683,863,911,8191} : Finset ℕ)=insert 911 ({3,7,11,17,23,31,43,47,67,83,257,331,607,661,683,863,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  by_cases hQ : 863∈Q
  · apply n52 ?_ ban
    rw [show ({5,19,863} : Finset ℕ)=insert 863 ({5,19} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n53 inc
    rw [show ({3,7,11,17,23,31,43,47,67,83,257,331,607,661,683,863,8191} : Finset ℕ)=insert 863 ({3,7,11,17,23,31,43,47,67,83,257,331,607,661,683,8191} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n48 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤4) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (81/64-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤81/64+1/(2:ℚ)^50))) (inc : ({5,19,683} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,43,47,67,83,257,331,607,661,8191} : Finset ℕ)) : False := by
  have n49 (inc : ({5,19,683,2731} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,23,31,43,47,67,83,257,331,607,661,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({2731} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
      1 47674 8191 (fun q : ℕ => if q=2731 then 32771 else 2)
    all_goals decide +kernel
  have n50 (inc : ({5,19,683} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,23,31,43,47,67,83,257,331,607,661,2731,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({683} : Finset ℕ) ({2,3,5,7,17,37} : Finset ℕ)
      1 6143 2047 (fun q : ℕ => if q=683 then 13937 else 2)
    all_goals decide +kernel
  by_cases hQ : 2731∈Q
  · apply n49 ?_ ban
    rw [show ({5,19,683,2731} : Finset ℕ)=insert 2731 ({5,19,683} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n50 inc
    rw [show ({3,7,11,17,23,31,43,47,67,83,257,331,607,661,2731,8191} : Finset ℕ)=insert 2731 ({3,7,11,17,23,31,43,47,67,83,257,331,607,661,8191} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n44 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤4) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (81/64-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤81/64+1/(2:ℚ)^50))) (inc : ({5,19,607} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,43,47,67,83,257,331,661,6143,6911,7283,8191,19423} : Finset ℕ)) : False := by
  have n45 (inc : ({5,19,607,21851} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,23,31,43,47,67,83,257,331,661,6143,6911,7283,8191,19423} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({21851} : Finset ℕ) ({11} : Finset ℕ)
      1 16647 3855 (fun q : ℕ => if q=21851 then 16647 else 2)
    all_goals decide +kernel
  have n46 (inc : ({5,19,607} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,23,31,43,47,67,83,257,331,661,6143,6911,7283,8191,19423,21851} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({607} : Finset ℕ) ({2,3,5,7,11,17,23} : Finset ℕ)
      3 27647 3276 (fun q : ℕ => if q=607 then 28975 else 2)
    all_goals decide +kernel
  by_cases hQ : 21851∈Q
  · apply n45 ?_ ban
    rw [show ({5,19,607,21851} : Finset ℕ)=insert 21851 ({5,19,607} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n46 inc
    rw [show ({3,7,11,17,23,31,43,47,67,83,257,331,661,6143,6911,7283,8191,19423,21851} : Finset ℕ)=insert 21851 ({3,7,11,17,23,31,43,47,67,83,257,331,661,6143,6911,7283,8191,19423} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n43 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤4) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (81/64-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤81/64+1/(2:ℚ)^50))) (inc : ({5,19,607,19423} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,43,47,67,83,257,331,661,6143,6911,7283,8191} : Finset ℕ)) : False := by
  apply low_node h inc ban ({131071,524287} : Finset ℕ) ({19423} : Finset ℕ) ({2,3,5,7,11,17,23} : Finset ℕ)
    3 27647 3942 (fun q : ℕ => if q=19423 then 114010 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n38 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤4) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (81/64-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤81/64+1/(2:ℚ)^50))) (inc : ({5,19,607} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,43,47,67,83,257,331,661,6143,8191} : Finset ℕ)) : False := by
  have n39 (inc : ({5,19,607,6911} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,23,31,43,47,67,83,257,331,661,6143,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({607,6911} : Finset ℕ) ({2,3,7} : Finset ℕ)
      0 2 6232 (fun q : ℕ => if q=607 then 19423 else if q=6911 then 52096 else 2)
    all_goals decide +kernel
  have n41 (inc : ({5,19,607,7283} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,23,31,43,47,67,83,257,331,661,6143,6911,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({7283} : Finset ℕ) ({2,3,5,7,11,23,191} : Finset ℕ)
      2 49940 5957 (fun q : ℕ => if q=7283 then 29131 else 2)
    all_goals decide +kernel
  have n42 (inc : ({5,19,607} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,23,31,43,47,67,83,257,331,661,6143,6911,7283,8191} : Finset ℕ)) : False := by
    by_cases hQ : 19423∈Q
    · apply n43 h ?_ ban
      rw [show ({5,19,607,19423} : Finset ℕ)=insert 19423 ({5,19,607} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n44 h inc
      rw [show ({3,7,11,17,23,31,43,47,67,83,257,331,661,6143,6911,7283,8191,19423} : Finset ℕ)=insert 19423 ({3,7,11,17,23,31,43,47,67,83,257,331,661,6143,6911,7283,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n40 (inc : ({5,19,607} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,23,31,43,47,67,83,257,331,661,6143,6911,8191} : Finset ℕ)) : False := by
    by_cases hQ : 7283∈Q
    · apply n41 ?_ ban
      rw [show ({5,19,607,7283} : Finset ℕ)=insert 7283 ({5,19,607} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n42 inc
      rw [show ({3,7,11,17,23,31,43,47,67,83,257,331,661,6143,6911,7283,8191} : Finset ℕ)=insert 7283 ({3,7,11,17,23,31,43,47,67,83,257,331,661,6143,6911,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  by_cases hQ : 6911∈Q
  · apply n39 ?_ ban
    rw [show ({5,19,607,6911} : Finset ℕ)=insert 6911 ({5,19,607} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n40 inc
    rw [show ({3,7,11,17,23,31,43,47,67,83,257,331,661,6143,6911,8191} : Finset ℕ)=insert 6911 ({3,7,11,17,23,31,43,47,67,83,257,331,661,6143,8191} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n31 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤4) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (81/64-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤81/64+1/(2:ℚ)^50))) (inc : ({5,19,607,6143} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,43,47,67,83,257,331,661,7283,8191,19423,21851} : Finset ℕ)) : False := by
  have n33 (inc : ({5,19,607,6143,24571,58271} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,23,31,43,47,67,83,257,331,661,7283,8191,19423,21851} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({24571,58271} : Finset ℕ) ({2,5,11,23,157} : Finset ℕ)
      1 91721 11834 (fun q : ℕ => if q=24571 then 91721 else if q=58271 then 91721 else 2)
    all_goals decide +kernel
  have n34 (inc : ({5,19,607,6143,24571} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,23,31,43,47,67,83,257,331,661,7283,8191,19423,21851,58271} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({607,24571} : Finset ℕ) ({2,3,5,7,11,23,43,157,191} : Finset ℕ)
      2 73727 9836 (fun q : ℕ => if q=607 then 87407 else if q=24571 then 367562 else 2)
    all_goals decide +kernel
  have n32 (inc : ({5,19,607,6143,24571} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,23,31,43,47,67,83,257,331,661,7283,8191,19423,21851} : Finset ℕ)) : False := by
    by_cases hQ : 58271∈Q
    · apply n33 ?_ ban
      rw [show ({5,19,607,6143,24571,58271} : Finset ℕ)=insert 58271 ({5,19,607,6143,24571} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n34 inc
      rw [show ({3,7,11,17,23,31,43,47,67,83,257,331,661,7283,8191,19423,21851,58271} : Finset ℕ)=insert 58271 ({3,7,11,17,23,31,43,47,67,83,257,331,661,7283,8191,19423,21851} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n36 (inc : ({5,19,607,6143,36857} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,23,31,43,47,67,83,257,331,661,7283,8191,19423,21851,24571} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({607,36857} : Finset ℕ) ({2,3,5,7,11,23} : Finset ℕ)
      1 64704 8678 (fun q : ℕ => if q=607 then 58271 else if q=36857 then 64704 else 2)
    all_goals decide +kernel
  have n37 (inc : ({5,19,607,6143} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,23,31,43,47,67,83,257,331,661,7283,8191,19423,21851,24571,36857} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({607,6143} : Finset ℕ) ({2,3,5,7,11,23,191} : Finset ℕ)
      2 67453 7024 (fun q : ℕ => if q=607 then 58271 else if q=6143 then 67453 else 2)
    all_goals decide +kernel
  have n35 (inc : ({5,19,607,6143} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,23,31,43,47,67,83,257,331,661,7283,8191,19423,21851,24571} : Finset ℕ)) : False := by
    by_cases hQ : 36857∈Q
    · apply n36 ?_ ban
      rw [show ({5,19,607,6143,36857} : Finset ℕ)=insert 36857 ({5,19,607,6143} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n37 inc
      rw [show ({3,7,11,17,23,31,43,47,67,83,257,331,661,7283,8191,19423,21851,24571,36857} : Finset ℕ)=insert 36857 ({3,7,11,17,23,31,43,47,67,83,257,331,661,7283,8191,19423,21851,24571} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  by_cases hQ : 24571∈Q
  · apply n32 ?_ ban
    rw [show ({5,19,607,6143,24571} : Finset ℕ)=insert 24571 ({5,19,607,6143} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n35 inc
    rw [show ({3,7,11,17,23,31,43,47,67,83,257,331,661,7283,8191,19423,21851,24571} : Finset ℕ)=insert 24571 ({3,7,11,17,23,31,43,47,67,83,257,331,661,7283,8191,19423,21851} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n28 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤4) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (81/64-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤81/64+1/(2:ℚ)^50))) (inc : ({5,19,607,6143,21851} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,43,47,67,83,257,331,661,7283,8191,19423} : Finset ℕ)) : False := by
  have n29 (inc : ({5,19,607,6143,21851,24571} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,23,31,43,47,67,83,257,331,661,7283,8191,19423} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({21851,24571} : Finset ℕ) ({2,3,157} : Finset ℕ)
      0 2 17890 (fun q : ℕ => if q=21851 then 87403 else if q=24571 then 143565 else 2)
    all_goals decide +kernel
  have n30 (inc : ({5,19,607,6143,21851} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,23,31,43,47,67,83,257,331,661,7283,8191,19423,24571} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({6143,21851} : Finset ℕ) ({2,3} : Finset ℕ)
      0 2 10352 (fun q : ℕ => if q=6143 then 51606 else if q=21851 then 51606 else 2)
    all_goals decide +kernel
  by_cases hQ : 24571∈Q
  · apply n29 ?_ ban
    rw [show ({5,19,607,6143,21851,24571} : Finset ℕ)=insert 24571 ({5,19,607,6143,21851} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n30 inc
    rw [show ({3,7,11,17,23,31,43,47,67,83,257,331,661,7283,8191,19423,24571} : Finset ℕ)=insert 24571 ({3,7,11,17,23,31,43,47,67,83,257,331,661,7283,8191,19423} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n22 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤4) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (81/64-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤81/64+1/(2:ℚ)^50))) (inc : ({5,19,607,6143,19423} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,43,47,67,83,257,331,661,7283,8191,24571} : Finset ℕ)) : False := by
  have n23 (inc : ({5,19,607,6143,19423,36857} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,23,31,43,47,67,83,257,331,661,7283,8191,24571} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({19423,36857} : Finset ℕ) ({2,3,5,23,197} : Finset ℕ)
      1 145471 15688 (fun q : ℕ => if q=19423 then 116537 else if q=36857 then 145471 else 2)
    all_goals decide +kernel
  have n25 (inc : ({5,19,607,6143,19423,73727} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,23,31,43,47,67,83,257,331,661,7283,8191,24571,36857} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({6143,19423,73727} : Finset ℕ) ({2,3,5,7} : Finset ℕ)
      0 2 12934 (fun q : ℕ => if q=6143 then 103045 else if q=19423 then 103045 else if q=73727 then 103045 else 2)
    all_goals decide +kernel
  have n26 (inc : ({5,19,607,6143,19423} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,23,31,43,47,67,83,257,331,661,7283,8191,24571,36857,73727} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({6143,19423} : Finset ℕ) ({2,3,5,7,11,23,191,197} : Finset ℕ)
      2 111726 11004 (fun q : ℕ => if q=6143 then 110573 else if q=19423 then 111726 else 2)
    all_goals decide +kernel
  have n24 (inc : ({5,19,607,6143,19423} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,23,31,43,47,67,83,257,331,661,7283,8191,24571,36857} : Finset ℕ)) : False := by
    by_cases hQ : 73727∈Q
    · apply n25 ?_ ban
      rw [show ({5,19,607,6143,19423,73727} : Finset ℕ)=insert 73727 ({5,19,607,6143,19423} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n26 inc
      rw [show ({3,7,11,17,23,31,43,47,67,83,257,331,661,7283,8191,24571,36857,73727} : Finset ℕ)=insert 73727 ({3,7,11,17,23,31,43,47,67,83,257,331,661,7283,8191,24571,36857} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  by_cases hQ : 36857∈Q
  · apply n23 ?_ ban
    rw [show ({5,19,607,6143,19423,36857} : Finset ℕ)=insert 36857 ({5,19,607,6143,19423} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n24 inc
    rw [show ({3,7,11,17,23,31,43,47,67,83,257,331,661,7283,8191,24571,36857} : Finset ℕ)=insert 36857 ({3,7,11,17,23,31,43,47,67,83,257,331,661,7283,8191,24571} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n17 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤4) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (81/64-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤81/64+1/(2:ℚ)^50))) (inc : ({5,19,607,6143,19423,24571} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,43,47,67,83,257,331,661,7283,8191} : Finset ℕ)) : False := by
  have n18 (inc : ({5,19,607,6143,19423,24571,73727} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,23,31,43,47,67,83,257,331,661,7283,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({19423,24571,73727} : Finset ℕ) ({2,3,5,7,79,157} : Finset ℕ)
      0 2 27314 (fun q : ℕ => if q=19423 then 155383 else if q=24571 then 786271 else if q=73727 then 945902 else 2)
    all_goals decide +kernel
  have n20 (inc : ({5,19,607,6143,19423,24571,116537} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,23,31,43,47,67,83,257,331,661,7283,8191,73727} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({24571,116537} : Finset ℕ) ({2,3,5,7,23,157,197,421} : Finset ℕ)
      1 266525 24041 (fun q : ℕ => if q=24571 then 266525 else if q=116537 then 266525 else 2)
    all_goals decide +kernel
  have n21 (inc : ({5,19,607,6143,19423,24571} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,23,31,43,47,67,83,257,331,661,7283,8191,73727,116537} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({19423,24571} : Finset ℕ) ({2,3,5,7,23,43,157,191,197,421} : Finset ℕ)
      2 294911 19930 (fun q : ℕ => if q=19423 then 155383 else if q=24571 then 429362 else 2)
    all_goals decide +kernel
  have n19 (inc : ({5,19,607,6143,19423,24571} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,23,31,43,47,67,83,257,331,661,7283,8191,73727} : Finset ℕ)) : False := by
    by_cases hQ : 116537∈Q
    · apply n20 ?_ ban
      rw [show ({5,19,607,6143,19423,24571,116537} : Finset ℕ)=insert 116537 ({5,19,607,6143,19423,24571} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n21 inc
      rw [show ({3,7,11,17,23,31,43,47,67,83,257,331,661,7283,8191,73727,116537} : Finset ℕ)=insert 116537 ({3,7,11,17,23,31,43,47,67,83,257,331,661,7283,8191,73727} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  by_cases hQ : 73727∈Q
  · apply n18 ?_ ban
    rw [show ({5,19,607,6143,19423,24571,73727} : Finset ℕ)=insert 73727 ({5,19,607,6143,19423,24571} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n19 inc
    rw [show ({3,7,11,17,23,31,43,47,67,83,257,331,661,7283,8191,73727} : Finset ℕ)=insert 73727 ({3,7,11,17,23,31,43,47,67,83,257,331,661,7283,8191} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n11 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤4) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (81/64-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤81/64+1/(2:ℚ)^50))) (inc : ({5,19,607,6143,7283,524287} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,43,47,67,83,257,331,661,8191,786431} : Finset ℕ)) : False := by
  have n12 (inc : ({5,19,607,6143,7283,524287,1048573} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,23,31,43,47,67,83,257,331,661,8191,786431} : Finset ℕ)) : False := by
    apply low_node h inc ban (∅ : Finset ℕ) ({6143,7283,1048573} : Finset ℕ) ({2,3,5,7,13,71,151,241,383} : Finset ℕ)
      1 6657925 454978 (fun q : ℕ => if q=6143 then 1572607 else if q=7283 then 6657925 else if q=1048573 then 6291437 else 2)
    all_goals decide +kernel
  have n13 (inc : ({5,19,607,6143,7283,524287} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,23,31,43,47,67,83,257,331,661,8191,786431,1048573} : Finset ℕ)) : False := by
    apply low_node h inc ban (∅ : Finset ℕ) ({6143,7283,524287} : Finset ℕ) ({2,3,5,7,11,13,71,151,241,383} : Finset ℕ)
      1 3234748 317300 (fun q : ℕ => if q=6143 then 1572607 else if q=7283 then 3234748 else if q=524287 then 3145721 else 2)
    all_goals decide +kernel
  by_cases hQ : 1048573∈Q
  · apply n12 ?_ ban
    rw [show ({5,19,607,6143,7283,524287,1048573} : Finset ℕ)=insert 1048573 ({5,19,607,6143,7283,524287} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n13 inc
    rw [show ({3,7,11,17,23,31,43,47,67,83,257,331,661,8191,786431,1048573} : Finset ℕ)=insert 1048573 ({3,7,11,17,23,31,43,47,67,83,257,331,661,8191,786431} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n6 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤4) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (81/64-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤81/64+1/(2:ℚ)^50))) (inc : ({5,19,607,6143,7283,524287,786431} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,43,47,67,83,257,331,661,8191} : Finset ℕ)) : False := by
  have n8 (inc : ({5,19,607,6143,7283,524287,786431,1048573,1572607} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,23,31,43,47,67,83,257,331,661,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban (∅ : Finset ℕ) ({7283,786431,1048573,1572607} : Finset ℕ) ({3,5,7,11} : Finset ℕ)
      0 2 3442918 (fun q : ℕ => if q=7283 then 28268485 else if q=786431 then 28268485 else if q=1048573 then 28268485 else if q=1572607 then 28268485 else 2)
    all_goals decide +kernel
  have n9 (inc : ({5,19,607,6143,7283,524287,786431,1048573} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,23,31,43,47,67,83,257,331,661,8191,1572607} : Finset ℕ)) : False := by
    apply low_node h inc ban (∅ : Finset ℕ) ({6143,7283,786431,1048573} : Finset ℕ) ({3,5,7,11,13} : Finset ℕ)
      0 2 1079519 (fun q : ℕ => if q=6143 then 8706183 else if q=7283 then 8706183 else if q=786431 then 8706183 else if q=1048573 then 8706183 else 2)
    all_goals decide +kernel
  have n7 (inc : ({5,19,607,6143,7283,524287,786431,1048573} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,23,31,43,47,67,83,257,331,661,8191} : Finset ℕ)) : False := by
    by_cases hQ : 1572607∈Q
    · apply n8 ?_ ban
      rw [show ({5,19,607,6143,7283,524287,786431,1048573,1572607} : Finset ℕ)=insert 1572607 ({5,19,607,6143,7283,524287,786431,1048573} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n9 inc
      rw [show ({3,7,11,17,23,31,43,47,67,83,257,331,661,8191,1572607} : Finset ℕ)=insert 1572607 ({3,7,11,17,23,31,43,47,67,83,257,331,661,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n10 (inc : ({5,19,607,6143,7283,524287,786431} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,23,31,43,47,67,83,257,331,661,8191,1048573} : Finset ℕ)) : False := by
    apply low_node h inc ban (∅ : Finset ℕ) ({6143,7283,524287,786431} : Finset ℕ) ({2,3,5,7,11,13} : Finset ℕ)
      0 2 531910 (fun q : ℕ => if q=6143 then 1572607 else if q=7283 then 9986847 else if q=524287 then 9986847 else if q=786431 then 9986847 else 2)
    all_goals decide +kernel
  by_cases hQ : 1048573∈Q
  · apply n7 ?_ ban
    rw [show ({5,19,607,6143,7283,524287,786431,1048573} : Finset ℕ)=insert 1048573 ({5,19,607,6143,7283,524287,786431} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n10 inc
    rw [show ({3,7,11,17,23,31,43,47,67,83,257,331,661,8191,1048573} : Finset ℕ)=insert 1048573 ({3,7,11,17,23,31,43,47,67,83,257,331,661,8191} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n3 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤4) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (81/64-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤81/64+1/(2:ℚ)^50))) (inc : ({5,19,607,6143} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,43,47,67,83,257,331,661,8191} : Finset ℕ)) : False := by
  have n5 (inc : ({5,19,607,6143,7283,524287} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,23,31,43,47,67,83,257,331,661,8191} : Finset ℕ)) : False := by
    by_cases hQ : 786431∈Q
    · apply n6 h ?_ ban
      rw [show ({5,19,607,6143,7283,524287,786431} : Finset ℕ)=insert 786431 ({5,19,607,6143,7283,524287} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n11 h inc
      rw [show ({3,7,11,17,23,31,43,47,67,83,257,331,661,8191,786431} : Finset ℕ)=insert 786431 ({3,7,11,17,23,31,43,47,67,83,257,331,661,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n14 (inc : ({5,19,607,6143,7283} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,23,31,43,47,67,83,257,331,661,8191,524287} : Finset ℕ)) : False := by
    apply low_node h inc ban (∅ : Finset ℕ) ({6143,7283} : Finset ℕ) ({3,5,7,11,13,71,241,383} : Finset ℕ)
      1 786431 197669 (fun q : ℕ => if q=6143 then 1572607 else if q=7283 then 1617374 else 2)
    all_goals decide +kernel
  have n4 (inc : ({5,19,607,6143,7283} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,23,31,43,47,67,83,257,331,661,8191} : Finset ℕ)) : False := by
    by_cases hQ : 524287∈Q
    · apply n5 ?_ ban
      rw [show ({5,19,607,6143,7283,524287} : Finset ℕ)=insert 524287 ({5,19,607,6143,7283} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n14 inc
      rw [show ({3,7,11,17,23,31,43,47,67,83,257,331,661,8191,524287} : Finset ℕ)=insert 524287 ({3,7,11,17,23,31,43,47,67,83,257,331,661,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n16 (inc : ({5,19,607,6143,19423} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,23,31,43,47,67,83,257,331,661,7283,8191} : Finset ℕ)) : False := by
    by_cases hQ : 24571∈Q
    · apply n17 h ?_ ban
      rw [show ({5,19,607,6143,19423,24571} : Finset ℕ)=insert 24571 ({5,19,607,6143,19423} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n22 h inc
      rw [show ({3,7,11,17,23,31,43,47,67,83,257,331,661,7283,8191,24571} : Finset ℕ)=insert 24571 ({3,7,11,17,23,31,43,47,67,83,257,331,661,7283,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n27 (inc : ({5,19,607,6143} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,23,31,43,47,67,83,257,331,661,7283,8191,19423} : Finset ℕ)) : False := by
    by_cases hQ : 21851∈Q
    · apply n28 h ?_ ban
      rw [show ({5,19,607,6143,21851} : Finset ℕ)=insert 21851 ({5,19,607,6143} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n31 h inc
      rw [show ({3,7,11,17,23,31,43,47,67,83,257,331,661,7283,8191,19423,21851} : Finset ℕ)=insert 21851 ({3,7,11,17,23,31,43,47,67,83,257,331,661,7283,8191,19423} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n15 (inc : ({5,19,607,6143} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,23,31,43,47,67,83,257,331,661,7283,8191} : Finset ℕ)) : False := by
    by_cases hQ : 19423∈Q
    · apply n16 ?_ ban
      rw [show ({5,19,607,6143,19423} : Finset ℕ)=insert 19423 ({5,19,607,6143} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n27 inc
      rw [show ({3,7,11,17,23,31,43,47,67,83,257,331,661,7283,8191,19423} : Finset ℕ)=insert 19423 ({3,7,11,17,23,31,43,47,67,83,257,331,661,7283,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  by_cases hQ : 7283∈Q
  · apply n4 ?_ ban
    rw [show ({5,19,607,6143,7283} : Finset ℕ)=insert 7283 ({5,19,607,6143} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n15 inc
    rw [show ({3,7,11,17,23,31,43,47,67,83,257,331,661,7283,8191} : Finset ℕ)=insert 7283 ({3,7,11,17,23,31,43,47,67,83,257,331,661,8191} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n0 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤4) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (81/64-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤81/64+1/(2:ℚ)^50))) (inc : ({5} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,7,11,17,23,31,43,47,67,83,257,331,661,8191} : Finset ℕ)) : False := by
  have n2 (inc : ({5,19,607} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,23,31,43,47,67,83,257,331,661,8191} : Finset ℕ)) : False := by
    by_cases hQ : 6143∈Q
    · apply n3 h ?_ ban
      rw [show ({5,19,607,6143} : Finset ℕ)=insert 6143 ({5,19,607} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n38 h inc
      rw [show ({3,7,11,17,23,31,43,47,67,83,257,331,661,6143,8191} : Finset ℕ)=insert 6143 ({3,7,11,17,23,31,43,47,67,83,257,331,661,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n47 (inc : ({5,19} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,23,31,43,47,67,83,257,331,607,661,8191} : Finset ℕ)) : False := by
    by_cases hQ : 683∈Q
    · apply n48 h ?_ ban
      rw [show ({5,19,683} : Finset ℕ)=insert 683 ({5,19} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n51 h inc
      rw [show ({3,7,11,17,23,31,43,47,67,83,257,331,607,661,683,8191} : Finset ℕ)=insert 683 ({3,7,11,17,23,31,43,47,67,83,257,331,607,661,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n1 (inc : ({5,19} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,23,31,43,47,67,83,257,331,661,8191} : Finset ℕ)) : False := by
    by_cases hQ : 607∈Q
    · apply n2 ?_ ban
      rw [show ({5,19,607} : Finset ℕ)=insert 607 ({5,19} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n47 inc
      rw [show ({3,7,11,17,23,31,43,47,67,83,257,331,607,661,8191} : Finset ℕ)=insert 607 ({3,7,11,17,23,31,43,47,67,83,257,331,661,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n69 (inc : ({5,29} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,31,43,47,67,83,257,331,661,8191} : Finset ℕ)) : False := by
    by_cases hQ : 71∈Q
    · apply n70 h ?_ ban
      rw [show ({5,29,71} : Finset ℕ)=insert 71 ({5,29} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n73 h inc
      rw [show ({3,7,11,17,19,23,31,43,47,67,71,83,257,331,661,8191} : Finset ℕ)=insert 71 ({3,7,11,17,19,23,31,43,47,67,83,257,331,661,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n122 (inc : ({5} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,29,31,43,47,67,83,257,331,661,8191} : Finset ℕ)) : False := by
    by_cases hQ : 53∈Q
    · apply n123 h ?_ ban
      rw [show ({5,53} : Finset ℕ)=insert 53 ({5} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n140 h inc
      rw [show ({3,7,11,17,19,23,29,31,43,47,53,67,83,257,331,661,8191} : Finset ℕ)=insert 53 ({3,7,11,17,19,23,29,31,43,47,67,83,257,331,661,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n68 (inc : ({5} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,7,11,17,19,23,31,43,47,67,83,257,331,661,8191} : Finset ℕ)) : False := by
    by_cases hQ : 29∈Q
    · apply n69 ?_ ban
      rw [show ({5,29} : Finset ℕ)=insert 29 ({5} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n122 inc
      rw [show ({3,7,11,17,19,23,29,31,43,47,67,83,257,331,661,8191} : Finset ℕ)=insert 29 ({3,7,11,17,19,23,31,43,47,67,83,257,331,661,8191} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  by_cases hQ : 19∈Q
  · apply n1 ?_ ban
    rw [show ({5,19} : Finset ℕ)=insert 19 ({5} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n68 inc
    rw [show ({3,7,11,17,19,23,31,43,47,67,83,257,331,661,8191} : Finset ℕ)=insert 19 ({3,7,11,17,23,31,43,47,67,83,257,331,661,8191} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem exclusion {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤4) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (81/64-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤81/64+1/(2:ℚ)^50)))
    (inc : ({5} : Finset ℕ)⊆Q) (ban : Disjoint Q ({3,7,11,17,23,31,43,47,67,83,257,331,661,8191} : Finset ℕ)) : False := n0 h inc ban
end ElevenEightLaterNeedsOne
namespace ElevenEightLateTwoNumeric
open Finset E5RemainderLeaves



set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem low_node {Q K D : Finset ℕ} {v : ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤v) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (9/8-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤9/8+1/(2:ℚ)^50)))
    (sub : K⊆Q) (ban : Disjoint Q D)
    (J R factors : Finset ℕ) (t g z : ℕ) (f : ℕ→ℕ)
    (root : (fun K : Finset ℕ => K.filter (fun q => ∀p∈K,¬q∣p+1)) K=R)
    (cost : (∑p∈K,(p+1).factorization 3)+t=v)
    (jpos : ∀p∈J,2≤p) (sz : ∀q∈R,2≤f q ∧ f q≤2^30) (gs : 2≤g ∧ g≤2^30)
    (ms : ∀p∈({3,7,31,127,8191,131071,524287}:Finset ℕ),p∈K ∨ p∈D ∨ p∈J ∨ (9/8+1/(2:ℚ)^50)<(fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) K*(((p:ℚ)+1)/p))
    (zp : 0<z) (cut : (9/8+1/(2:ℚ)^50)<(fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) K*(((z:ℚ)+1)/z))
    (cert : ∀W∈R.powerset,∀c : Fin (t+1),∀e : Fin 32,
      let p:=2^e.val*3^c.val*(∏q∈W,q)-1
      (if wn : W.Nonempty then f (W.min' wn) else g)≤p ∨ (W=∅ ∧ c.val=0) ∨
      p∈K ∨ p∈D ∨ (0<p ∧ p≤z) ∨ ∃d∈factors,1<d ∧ d<p ∧ d∣p)
    (gap : (fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) K*(((∏q∈R,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) (f q))*(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) g^t)*((∏p∈J,(fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1)) p)*(536870912/536870908)))<(9/8-1/(2:ℚ)^50)) :
    False := by
  have budget : (∑p∈Q\K,(p+1).factorization 3)≤t := by
    have dif : (∑p∈Q\K,(p+1).factorization 3)+(∑p∈K,(p+1).factorization 3)=∑p∈Q,(p+1).factorization 3 :=
      sum_sdiff sub
    have total := h.2.1
    omega
  have s : ∀q∈(fun K : Finset ℕ => K.filter (fun q => ∀p∈K,¬q∣p+1)) K,2≤f q ∧ f q≤2^30 := root ▸ sz
  have ready := E5RemainderLeaves.multi_upper (K:=K) (D:=D) (J:=J) (hi:=(9/8+1/(2:ℚ)^50)) (t:=t) (g:=g)
    f sub ban h.1 budget h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.2 jpos s gs ms (by
      rw [root]
      intro W hw c e
      let p := 2^e.val*3^c.val*(∏q∈W,q)-1
      rcases cert W hw c e with a|a|a|a|a|⟨d,_,above,below,dvd⟩
      · exact Or.inl a
      · exact Or.inr (Or.inl a)
      · exact Or.inr (Or.inr (Or.inl a))
      · exact Or.inr (Or.inr (Or.inr (Or.inl a)))
      · apply Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (cut.trans_le ?_)))))
        apply mul_le_mul_of_nonneg_left _ (prod_nonneg (fun x _ => by positivity))
        have hz : (0:ℚ)<z := by exact_mod_cast zp
        have hp : (0:ℚ)<p := by exact_mod_cast a.1
        apply (div_le_div_iff₀ hz hp).2
        have q : (p:ℚ)≤z := by exact_mod_cast a.2
        change ((z:ℚ)+1)*p≤((p:ℚ)+1)*z
        nlinarith only [q]
      · apply Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))
        intro hp
        rcases (Nat.dvd_prime hp).mp dvd with d1|de <;> omega)
  rw [root] at ready
  exact (not_lt_of_ge h.2.2.2.2.2.1) (ready.trans_lt gap)

end ElevenEightLateTwoNumeric
namespace ElevenEightLateTwoImpossible
open Finset E5RemainderLeaves ElevenEightLateTwoNumeric

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n65 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤2) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (9/8-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤9/8+1/(2:ℚ)^50))) (inc : ({31} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,11,17,23,43,47,67,83,257,331,661} : Finset ℕ)) : False := by
  have n67 (inc : ({31,61,71} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,23,43,47,67,83,257,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({61,71} : Finset ℕ) ({2} : Finset ℕ)
      0 2 17 (fun q : ℕ => if q=61 then 101 else if q=71 then 101 else 2)
    all_goals decide +kernel
  have n68 (inc : ({31,61} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,23,43,47,67,71,83,257,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({61} : Finset ℕ) ({2,5} : Finset ℕ)
      2 112 13 (fun q : ℕ => if q=61 then 112 else 2)
    all_goals decide +kernel
  have n66 (inc : ({31,61} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,23,43,47,67,83,257,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 71∈Q
    · apply n67 ?_ ban
      rw [show ({31,61,71} : Finset ℕ)=insert 71 ({31,61} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n68 inc
      rw [show ({3,5,7,11,17,23,43,47,67,71,83,257,331,661} : Finset ℕ)=insert 71 ({3,5,7,11,17,23,43,47,67,83,257,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n69 (inc : ({31} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,23,43,47,61,67,83,257,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({31} : Finset ℕ) ({2,3,5} : Finset ℕ)
      2 71 11 (fun q : ℕ => if q=31 then 147 else 2)
    all_goals decide +kernel
  by_cases hQ : 61∈Q
  · apply n66 ?_ ban
    rw [show ({31,61} : Finset ℕ)=insert 61 ({31} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n69 inc
    rw [show ({3,5,7,11,17,23,43,47,61,67,83,257,331,661} : Finset ℕ)=insert 61 ({3,5,7,11,17,23,43,47,67,83,257,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n62 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤2) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (9/8-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤9/8+1/(2:ℚ)^50))) (inc : ({31,47} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,11,17,23,43,67,83,257,331,661} : Finset ℕ)) : False := by
  have n63 (inc : ({31,47,61} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,23,43,67,83,257,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({47,61} : Finset ℕ) ({2,3,5,11} : Finset ℕ)
      1 184 20 (fun q : ℕ => if q=47 then 184 else if q=61 then 184 else 2)
    all_goals decide +kernel
  have n64 (inc : ({31,47} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,23,43,61,67,83,257,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({31,47} : Finset ℕ) ({2,3,5} : Finset ℕ)
      1 123 14 (fun q : ℕ => if q=31 then 123 else if q=47 then 123 else 2)
    all_goals decide +kernel
  by_cases hQ : 61∈Q
  · apply n63 ?_ ban
    rw [show ({31,47,61} : Finset ℕ)=insert 61 ({31,47} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n64 inc
    rw [show ({3,5,7,11,17,23,43,61,67,83,257,331,661} : Finset ℕ)=insert 61 ({3,5,7,11,17,23,43,67,83,257,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n55 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤2) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (9/8-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤9/8+1/(2:ℚ)^50))) (inc : ({23,31,61} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,11,17,43,47,67,83,127,137,257,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({23,61} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
    1 191 36 (fun q : ℕ => if q=23 then 243 else if q=61 then 243 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n54 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤2) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (9/8-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤9/8+1/(2:ℚ)^50))) (inc : ({23,31,61,137} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,11,17,43,47,67,83,127,257,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({61,137} : Finset ℕ) ({2,11} : Finset ℕ)
    0 2 49 (fun q : ℕ => if q=61 then 204 else if q=137 then 204 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n50 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤2) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (9/8-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤9/8+1/(2:ℚ)^50))) (inc : ({23,31,61,127} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,11,17,43,47,67,83,137,257,331,661} : Finset ℕ)) : False := by
  have n51 (inc : ({23,31,61,127,191} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,47,67,83,137,257,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({23,61,127,191} : Finset ℕ) ({2,3,7,11} : Finset ℕ)
      0 2 70 (fun q : ℕ => if q=23 then 367 else if q=61 then 487 else if q=127 then 924 else if q=191 then 924 else 2)
    all_goals decide +kernel
  have n52 (inc : ({23,31,61,127} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,47,67,83,137,191,257,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({23,61,127} : Finset ℕ) ({2,3,5,7,11} : Finset ℕ)
      1 383 51 (fun q : ℕ => if q=23 then 367 else if q=61 then 475 else if q=127 then 475 else 2)
    all_goals decide +kernel
  by_cases hQ : 191∈Q
  · apply n51 ?_ ban
    rw [show ({23,31,61,127,191} : Finset ℕ)=insert 191 ({23,31,61,127} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n52 inc
    rw [show ({3,5,7,11,17,43,47,67,83,137,191,257,331,661} : Finset ℕ)=insert 191 ({3,5,7,11,17,43,47,67,83,137,257,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n49 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤2) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (9/8-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤9/8+1/(2:ℚ)^50))) (inc : ({23,31,61,127,137} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,11,17,43,47,67,83,257,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({61,127,137} : Finset ℕ) ({2,3,11} : Finset ℕ)
    0 2 82 (fun q : ℕ => if q=61 then 487 else if q=127 then 518 else if q=137 then 518 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n46 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤2) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (9/8-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤9/8+1/(2:ℚ)^50))) (inc : ({23,31} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,11,17,43,47,67,83,257,331,661} : Finset ℕ)) : False := by
  have n48 (inc : ({23,31,61,127} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,47,67,83,257,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 137∈Q
    · apply n49 h ?_ ban
      rw [show ({23,31,61,127,137} : Finset ℕ)=insert 137 ({23,31,61,127} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n50 h inc
      rw [show ({3,5,7,11,17,43,47,67,83,137,257,331,661} : Finset ℕ)=insert 137 ({3,5,7,11,17,43,47,67,83,257,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n53 (inc : ({23,31,61} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,47,67,83,127,257,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 137∈Q
    · apply n54 h ?_ ban
      rw [show ({23,31,61,137} : Finset ℕ)=insert 137 ({23,31,61} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n55 h inc
      rw [show ({3,5,7,11,17,43,47,67,83,127,137,257,331,661} : Finset ℕ)=insert 137 ({3,5,7,11,17,43,47,67,83,127,257,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n47 (inc : ({23,31,61} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,47,67,83,257,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 127∈Q
    · apply n48 ?_ ban
      rw [show ({23,31,61,127} : Finset ℕ)=insert 127 ({23,31,61} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n53 inc
      rw [show ({3,5,7,11,17,43,47,67,83,127,257,331,661} : Finset ℕ)=insert 127 ({3,5,7,11,17,43,47,67,83,257,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n57 (inc : ({23,31,127} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,47,61,67,83,257,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({23,31,127} : Finset ℕ) ({2,3,5,7,11,13} : Finset ℕ)
      1 191 27 (fun q : ℕ => if q=23 then 137 else if q=31 then 389 else if q=127 then 389 else 2)
    all_goals decide +kernel
  have n58 (inc : ({23,31} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,47,61,67,83,127,257,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({23,31} : Finset ℕ) ({2,3,5,7} : Finset ℕ)
      1 140 22 (fun q : ℕ => if q=23 then 137 else if q=31 then 140 else 2)
    all_goals decide +kernel
  have n56 (inc : ({23,31} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,47,61,67,83,257,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 127∈Q
    · apply n57 ?_ ban
      rw [show ({23,31,127} : Finset ℕ)=insert 127 ({23,31} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n58 inc
      rw [show ({3,5,7,11,17,43,47,61,67,83,127,257,331,661} : Finset ℕ)=insert 127 ({3,5,7,11,17,43,47,61,67,83,257,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  by_cases hQ : 61∈Q
  · apply n47 ?_ ban
    rw [show ({23,31,61} : Finset ℕ)=insert 61 ({23,31} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n56 inc
    rw [show ({3,5,7,11,17,43,47,61,67,83,257,331,661} : Finset ℕ)=insert 61 ({3,5,7,11,17,43,47,67,83,257,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n42 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤2) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (9/8-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤9/8+1/(2:ℚ)^50))) (inc : ({23,31,47,61} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,367,487,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({23,47,61} : Finset ℕ) ({2,3,11} : Finset ℕ)
    0 2 161 (fun q : ℕ => if q=23 then 1237 else if q=47 then 751 else if q=61 then 1237 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n39 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤2) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (9/8-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤9/8+1/(2:ℚ)^50))) (inc : ({23,31,47,61,487} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,367,661} : Finset ℕ)) : False := by
  have n40 (inc : ({23,31,47,61,487,751} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,367,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({23,487,751} : Finset ℕ) ({2,3,7,19} : Finset ℕ)
      0 2 359 (fun q : ℕ => if q=23 then 1471 else if q=487 then 3461 else if q=751 then 3461 else 2)
    all_goals decide +kernel
  have n41 (inc : ({23,31,47,61,487} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,367,661,751} : Finset ℕ)) : False := by
    apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({23,47,487} : Finset ℕ) ({2,3,7} : Finset ℕ)
      0 2 242 (fun q : ℕ => if q=23 then 1471 else if q=47 then 1609 else if q=487 then 1609 else 2)
    all_goals decide +kernel
  by_cases hQ : 751∈Q
  · apply n40 ?_ ban
    rw [show ({23,31,47,61,487,751} : Finset ℕ)=insert 751 ({23,31,47,61,487} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n41 inc
    rw [show ({3,5,7,11,17,43,67,83,257,331,367,661,751} : Finset ℕ)=insert 751 ({3,5,7,11,17,43,67,83,257,331,367,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n33 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤2) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (9/8-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤9/8+1/(2:ℚ)^50))) (inc : ({23,31,47,61,367,733,751} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,487,661,1951} : Finset ℕ)) : False := by
  apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({61,733,751} : Finset ℕ) ({3,5,11,19,37} : Finset ℕ)
    0 2 1340 (fun q : ℕ => if q=61 then 26755 else if q=733 then 26755 else if q=751 then 6007 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n29 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤2) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (9/8-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤9/8+1/(2:ℚ)^50))) (inc : ({23,31,47,61,367,733,751,1951,8191} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,487,661,6007,15607} : Finset ℕ)) : False := by
  have n30 (inc : ({23,31,47,61,367,733,751,1951,8191,16381} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,487,661,6007,15607} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({733,751,1951,16381} : Finset ℕ) ({3,5,7,17,97,149,181} : Finset ℕ)
      0 2 19937 (fun q : ℕ => if q=733 then 260130 else if q=751 then 260130 else if q=1951 then 249727 else if q=16381 then 260130 else 2)
    all_goals decide +kernel
  have n31 (inc : ({23,31,47,61,367,733,751,1951,8191} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,487,661,6007,15607,16381} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({733,751,1951,8191} : Finset ℕ) ({3,5,7,149} : Finset ℕ)
      0 2 8992 (fun q : ℕ => if q=733 then 86845 else if q=751 then 86845 else if q=1951 then 86845 else if q=8191 then 86845 else 2)
    all_goals decide +kernel
  by_cases hQ : 16381∈Q
  · apply n30 ?_ ban
    rw [show ({23,31,47,61,367,733,751,1951,8191,16381} : Finset ℕ)=insert 16381 ({23,31,47,61,367,733,751,1951,8191} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n31 inc
    rw [show ({3,5,7,11,17,43,67,83,257,331,487,661,6007,15607,16381} : Finset ℕ)=insert 16381 ({3,5,7,11,17,43,67,83,257,331,487,661,6007,15607} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n28 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤2) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (9/8-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤9/8+1/(2:ℚ)^50))) (inc : ({23,31,47,61,367,733,751,1951,8191,15607} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,487,661,6007} : Finset ℕ)) : False := by
  apply low_node h inc ban ({131071,524287} : Finset ℕ) ({733,751,8191,15607} : Finset ℕ) ({3,5,7,17,97} : Finset ℕ)
    0 2 21218 (fun q : ℕ => if q=733 then 293880 else if q=751 then 293880 else if q=8191 then 262111 else if q=15607 then 293880 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n22 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤2) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (9/8-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤9/8+1/(2:ℚ)^50))) (inc : ({23,31,47,61,367,733,751,1951,6007,15607} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,487,661,499423} : Finset ℕ)) : False := by
  have n23 (inc : ({23,31,47,61,367,733,751,1951,6007,15607,524287} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,487,661,499423} : Finset ℕ)) : False := by
    apply low_node h inc ban (∅ : Finset ℕ) ({733,6007,15607,524287} : Finset ℕ) ({2,3,5,7,59,1103} : Finset ℕ)
      0 2 1190800 (fun q : ℕ => if q=733 then 8806261 else if q=6007 then 9913928 else if q=15607 then 9913928 else if q=524287 then 9913928 else 2)
    all_goals decide +kernel
  have n24 (inc : ({23,31,47,61,367,733,751,1951,6007,15607} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,487,661,499423,524287} : Finset ℕ)) : False := by
    apply low_node h inc ban (∅ : Finset ℕ) ({733,6007,15607} : Finset ℕ) ({3,5,1103} : Finset ℕ)
      0 2 364016 (fun q : ℕ => if q=733 then 2190045 else if q=6007 then 2190045 else if q=15607 then 2190045 else 2)
    all_goals decide +kernel
  by_cases hQ : 524287∈Q
  · apply n23 ?_ ban
    rw [show ({23,31,47,61,367,733,751,1951,6007,15607,524287} : Finset ℕ)=insert 524287 ({23,31,47,61,367,733,751,1951,6007,15607} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n24 inc
    rw [show ({3,5,7,11,17,43,67,83,257,331,487,661,499423,524287} : Finset ℕ)=insert 524287 ({3,5,7,11,17,43,67,83,257,331,487,661,499423} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n21 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤2) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (9/8-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤9/8+1/(2:ℚ)^50))) (inc : ({23,31,47,61,367,733,751,1951,6007,15607,499423} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,487,661} : Finset ℕ)) : False := by
  apply low_node h inc ban (∅ : Finset ℕ) ({733,6007,499423} : Finset ℕ) ({2,3,5,7,1103} : Finset ℕ)
    0 2 1342618 (fun q : ℕ => if q=733 then 8137115 else if q=6007 then 8137115 else if q=499423 then 8137115 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n18 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤2) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (9/8-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤9/8+1/(2:ℚ)^50))) (inc : ({23,31,47,61,367,733,751,1951} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,487,661} : Finset ℕ)) : False := by
  have n20 (inc : ({23,31,47,61,367,733,751,1951,6007,15607} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,487,661} : Finset ℕ)) : False := by
    by_cases hQ : 499423∈Q
    · apply n21 h ?_ ban
      rw [show ({23,31,47,61,367,733,751,1951,6007,15607,499423} : Finset ℕ)=insert 499423 ({23,31,47,61,367,733,751,1951,6007,15607} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n22 h inc
      rw [show ({3,5,7,11,17,43,67,83,257,331,487,661,499423} : Finset ℕ)=insert 499423 ({3,5,7,11,17,43,67,83,257,331,487,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n25 (inc : ({23,31,47,61,367,733,751,1951,6007} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,487,661,15607} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({733,1951,6007} : Finset ℕ) ({3,5,17,149} : Finset ℕ)
      0 2 14965 (fun q : ℕ => if q=733 then 125687 else if q=1951 then 125687 else if q=6007 then 125687 else 2)
    all_goals decide +kernel
  have n19 (inc : ({23,31,47,61,367,733,751,1951,6007} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,487,661} : Finset ℕ)) : False := by
    by_cases hQ : 15607∈Q
    · apply n20 ?_ ban
      rw [show ({23,31,47,61,367,733,751,1951,6007,15607} : Finset ℕ)=insert 15607 ({23,31,47,61,367,733,751,1951,6007} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n25 inc
      rw [show ({3,5,7,11,17,43,67,83,257,331,487,661,15607} : Finset ℕ)=insert 15607 ({3,5,7,11,17,43,67,83,257,331,487,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n27 (inc : ({23,31,47,61,367,733,751,1951,8191} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,487,661,6007} : Finset ℕ)) : False := by
    by_cases hQ : 15607∈Q
    · apply n28 h ?_ ban
      rw [show ({23,31,47,61,367,733,751,1951,8191,15607} : Finset ℕ)=insert 15607 ({23,31,47,61,367,733,751,1951,8191} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n29 h inc
      rw [show ({3,5,7,11,17,43,67,83,257,331,487,661,6007,15607} : Finset ℕ)=insert 15607 ({3,5,7,11,17,43,67,83,257,331,487,661,6007} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n32 (inc : ({23,31,47,61,367,733,751,1951} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,487,661,6007,8191} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({733,751,1951} : Finset ℕ) ({3,5,7,11} : Finset ℕ)
      0 2 4286 (fun q : ℕ => if q=733 then 46486 else if q=751 then 46486 else if q=1951 then 15607 else 2)
    all_goals decide +kernel
  have n26 (inc : ({23,31,47,61,367,733,751,1951} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,487,661,6007} : Finset ℕ)) : False := by
    by_cases hQ : 8191∈Q
    · apply n27 ?_ ban
      rw [show ({23,31,47,61,367,733,751,1951,8191} : Finset ℕ)=insert 8191 ({23,31,47,61,367,733,751,1951} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n32 inc
      rw [show ({3,5,7,11,17,43,67,83,257,331,487,661,6007,8191} : Finset ℕ)=insert 8191 ({3,5,7,11,17,43,67,83,257,331,487,661,6007} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  by_cases hQ : 6007∈Q
  · apply n19 ?_ ban
    rw [show ({23,31,47,61,367,733,751,1951,6007} : Finset ℕ)=insert 6007 ({23,31,47,61,367,733,751,1951} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n26 inc
    rw [show ({3,5,7,11,17,43,67,83,257,331,487,661,6007} : Finset ℕ)=insert 6007 ({3,5,7,11,17,43,67,83,257,331,487,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n15 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤2) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (9/8-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤9/8+1/(2:ℚ)^50))) (inc : ({23,31,47,61,367} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,487,661} : Finset ℕ)) : False := by
  have n17 (inc : ({23,31,47,61,367,733,751} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,487,661} : Finset ℕ)) : False := by
    by_cases hQ : 1951∈Q
    · apply n18 h ?_ ban
      rw [show ({23,31,47,61,367,733,751,1951} : Finset ℕ)=insert 1951 ({23,31,47,61,367,733,751} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n33 h inc
      rw [show ({3,5,7,11,17,43,67,83,257,331,487,661,1951} : Finset ℕ)=insert 1951 ({3,5,7,11,17,43,67,83,257,331,487,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n34 (inc : ({23,31,47,61,367,733} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,487,661,751} : Finset ℕ)) : False := by
    apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({47,61,733} : Finset ℕ) ({2,3,5,31} : Finset ℕ)
      0 2 481 (fun q : ℕ => if q=47 then 5077 else if q=61 then 1951 else if q=733 then 5077 else 2)
    all_goals decide +kernel
  have n16 (inc : ({23,31,47,61,367,733} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,487,661} : Finset ℕ)) : False := by
    by_cases hQ : 751∈Q
    · apply n17 ?_ ban
      rw [show ({23,31,47,61,367,733,751} : Finset ℕ)=insert 751 ({23,31,47,61,367,733} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n34 inc
      rw [show ({3,5,7,11,17,43,67,83,257,331,487,661,751} : Finset ℕ)=insert 751 ({3,5,7,11,17,43,67,83,257,331,487,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n36 (inc : ({23,31,47,61,367,751} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,487,661,733} : Finset ℕ)) : False := by
    apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({61,367,751} : Finset ℕ) ({2,3,5,19} : Finset ℕ)
      0 2 473 (fun q : ℕ => if q=61 then 1951 else if q=367 then 4875 else if q=751 then 4875 else 2)
    all_goals decide +kernel
  have n37 (inc : ({23,31,47,61,367} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,487,661,733,751} : Finset ℕ)) : False := by
    apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({47,61,367} : Finset ℕ) ({2,3} : Finset ℕ)
      0 2 290 (fun q : ℕ => if q=47 then 1889 else if q=61 then 1889 else if q=367 then 1889 else 2)
    all_goals decide +kernel
  have n35 (inc : ({23,31,47,61,367} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,487,661,733} : Finset ℕ)) : False := by
    by_cases hQ : 751∈Q
    · apply n36 ?_ ban
      rw [show ({23,31,47,61,367,751} : Finset ℕ)=insert 751 ({23,31,47,61,367} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n37 inc
      rw [show ({3,5,7,11,17,43,67,83,257,331,487,661,733,751} : Finset ℕ)=insert 751 ({3,5,7,11,17,43,67,83,257,331,487,661,733} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  by_cases hQ : 733∈Q
  · apply n16 ?_ ban
    rw [show ({23,31,47,61,367,733} : Finset ℕ)=insert 733 ({23,31,47,61,367} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n35 inc
    rw [show ({3,5,7,11,17,43,67,83,257,331,487,661,733} : Finset ℕ)=insert 733 ({3,5,7,11,17,43,67,83,257,331,487,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n10 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤2) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (9/8-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤9/8+1/(2:ℚ)^50))) (inc : ({23,31,47,61,367,487,733,131071} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,661,137803} : Finset ℕ)) : False := by
  apply low_node h inc ban ({524287} : Finset ℕ) ({47,487,733,131071} : Finset ℕ) ({2,3,5,11,17,23} : Finset ℕ)
    0 2 57260 (fun q : ℕ => if q=47 then 586439 else if q=487 then 586439 else if q=733 then 586439 else if q=131071 then 586439 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n9 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤2) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (9/8-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤9/8+1/(2:ℚ)^50))) (inc : ({23,31,47,61,367,487,733,131071,137803} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,661} : Finset ℕ)) : False := by
  apply low_node h inc ban ({524287} : Finset ℕ) ({487,131071,137803} : Finset ℕ) ({2,3,5,11,23} : Finset ℕ)
    0 2 97970 (fun q : ℕ => if q=487 then 939710 else if q=131071 then 939710 else if q=137803 then 939710 else 2)
  all_goals decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n6 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤2) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (9/8-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤9/8+1/(2:ℚ)^50))) (inc : ({23,31,47,61,367,487} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,661} : Finset ℕ)) : False := by
  have n8 (inc : ({23,31,47,61,367,487,733,131071} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 137803∈Q
    · apply n9 h ?_ ban
      rw [show ({23,31,47,61,367,487,733,131071,137803} : Finset ℕ)=insert 137803 ({23,31,47,61,367,487,733,131071} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n10 h inc
      rw [show ({3,5,7,11,17,43,67,83,257,331,661,137803} : Finset ℕ)=insert 137803 ({3,5,7,11,17,43,67,83,257,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n11 (inc : ({23,31,47,61,367,487,733} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,661,131071} : Finset ℕ)) : False := by
    apply low_node h inc ban ({524287} : Finset ℕ) ({47,487,733} : Finset ℕ) ({2,3,5,17,23} : Finset ℕ)
      0 2 39850 (fun q : ℕ => if q=47 then 137803 else if q=487 then 591925 else if q=733 then 591925 else 2)
    all_goals decide +kernel
  have n7 (inc : ({23,31,47,61,367,487,733} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 131071∈Q
    · apply n8 ?_ ban
      rw [show ({23,31,47,61,367,487,733,131071} : Finset ℕ)=insert 131071 ({23,31,47,61,367,487,733} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n11 inc
      rw [show ({3,5,7,11,17,43,67,83,257,331,661,131071} : Finset ℕ)=insert 131071 ({3,5,7,11,17,43,67,83,257,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n13 (inc : ({23,31,47,61,367,487,751} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,661,733} : Finset ℕ)) : False := by
    apply low_node h inc ban ({131071,524287} : Finset ℕ) ({367,487,751} : Finset ℕ) ({3,5,7,97} : Finset ℕ)
      0 2 17316 (fun q : ℕ => if q=367 then 155173 else if q=487 then 155173 else if q=751 then 155173 else 2)
    all_goals decide +kernel
  have n14 (inc : ({23,31,47,61,367,487} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,661,733,751} : Finset ℕ)) : False := by
    apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({47,367,487} : Finset ℕ) ({3,5,7,31} : Finset ℕ)
      0 2 719 (fun q : ℕ => if q=47 then 5333 else if q=367 then 5333 else if q=487 then 5333 else 2)
    all_goals decide +kernel
  have n12 (inc : ({23,31,47,61,367,487} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,661,733} : Finset ℕ)) : False := by
    by_cases hQ : 751∈Q
    · apply n13 ?_ ban
      rw [show ({23,31,47,61,367,487,751} : Finset ℕ)=insert 751 ({23,31,47,61,367,487} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n14 inc
      rw [show ({3,5,7,11,17,43,67,83,257,331,661,733,751} : Finset ℕ)=insert 751 ({3,5,7,11,17,43,67,83,257,331,661,733} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  by_cases hQ : 733∈Q
  · apply n7 ?_ ban
    rw [show ({23,31,47,61,367,487,733} : Finset ℕ)=insert 733 ({23,31,47,61,367,487} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n12 inc
    rw [show ({3,5,7,11,17,43,67,83,257,331,661,733} : Finset ℕ)=insert 733 ({3,5,7,11,17,43,67,83,257,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n3 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤2) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (9/8-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤9/8+1/(2:ℚ)^50))) (inc : ({23,31,47} : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,661} : Finset ℕ)) : False := by
  have n5 (inc : ({23,31,47,61,367} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 487∈Q
    · apply n6 h ?_ ban
      rw [show ({23,31,47,61,367,487} : Finset ℕ)=insert 487 ({23,31,47,61,367} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n15 h inc
      rw [show ({3,5,7,11,17,43,67,83,257,331,487,661} : Finset ℕ)=insert 487 ({3,5,7,11,17,43,67,83,257,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n38 (inc : ({23,31,47,61} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,367,661} : Finset ℕ)) : False := by
    by_cases hQ : 487∈Q
    · apply n39 h ?_ ban
      rw [show ({23,31,47,61,487} : Finset ℕ)=insert 487 ({23,31,47,61} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n42 h inc
      rw [show ({3,5,7,11,17,43,67,83,257,331,367,487,661} : Finset ℕ)=insert 487 ({3,5,7,11,17,43,67,83,257,331,367,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n4 (inc : ({23,31,47,61} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 367∈Q
    · apply n5 ?_ ban
      rw [show ({23,31,47,61,367} : Finset ℕ)=insert 367 ({23,31,47,61} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n38 inc
      rw [show ({3,5,7,11,17,43,67,83,257,331,367,661} : Finset ℕ)=insert 367 ({3,5,7,11,17,43,67,83,257,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n44 (inc : ({23,31,47,127} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,61,67,83,257,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({23,31,47,127} : Finset ℕ) ({2,3,7,11,13} : Finset ℕ)
      0 2 68 (fun q : ℕ => if q=23 then 367 else if q=31 then 677 else if q=47 then 677 else if q=127 then 677 else 2)
    all_goals decide +kernel
  have n45 (inc : ({23,31,47} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,61,67,83,127,257,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({8191,131071,524287} : Finset ℕ) ({23,31,47} : Finset ℕ) ({2,3,7,11,13} : Finset ℕ)
      0 2 44 (fun q : ℕ => if q=23 then 271 else if q=31 then 271 else if q=47 then 271 else 2)
    all_goals decide +kernel
  have n43 (inc : ({23,31,47} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,61,67,83,257,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 127∈Q
    · apply n44 ?_ ban
      rw [show ({23,31,47,127} : Finset ℕ)=insert 127 ({23,31,47} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n45 inc
      rw [show ({3,5,7,11,17,43,61,67,83,127,257,331,661} : Finset ℕ)=insert 127 ({3,5,7,11,17,43,61,67,83,257,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  by_cases hQ : 61∈Q
  · apply n4 ?_ ban
    rw [show ({23,31,47,61} : Finset ℕ)=insert 61 ({23,31,47} : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n43 inc
    rw [show ({3,5,7,11,17,43,61,67,83,257,331,661} : Finset ℕ)=insert 61 ({3,5,7,11,17,43,67,83,257,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem n0 {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤2) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (9/8-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤9/8+1/(2:ℚ)^50))) (inc : (∅ : Finset ℕ)⊆Q)
    (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,661} : Finset ℕ)) : False := by
  have n2 (inc : ({23,31} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 47∈Q
    · apply n3 h ?_ ban
      rw [show ({23,31,47} : Finset ℕ)=insert 47 ({23,31} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n46 h inc
      rw [show ({3,5,7,11,17,43,47,67,83,257,331,661} : Finset ℕ)=insert 47 ({3,5,7,11,17,43,67,83,257,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n59 (inc : ({23} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,31,43,67,83,257,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) ({23} : Finset ℕ) ({2,3,7} : Finset ℕ)
      1 47 12 (fun q : ℕ => if q=23 then 121 else 2)
    all_goals decide +kernel
  have n1 (inc : ({23} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 31∈Q
    · apply n2 ?_ ban
      rw [show ({23,31} : Finset ℕ)=insert 31 ({23} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n59 inc
      rw [show ({3,5,7,11,17,31,43,67,83,257,331,661} : Finset ℕ)=insert 31 ({3,5,7,11,17,43,67,83,257,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n61 (inc : ({31} : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,23,43,67,83,257,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 47∈Q
    · apply n62 h ?_ ban
      rw [show ({31,47} : Finset ℕ)=insert 47 ({31} : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n65 h inc
      rw [show ({3,5,7,11,17,23,43,47,67,83,257,331,661} : Finset ℕ)=insert 47 ({3,5,7,11,17,23,43,67,83,257,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  have n70 (inc : (∅ : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,23,31,43,67,83,257,331,661} : Finset ℕ)) : False := by
    apply low_node h inc ban ({127,8191,131071,524287} : Finset ℕ) (∅ : Finset ℕ) ({2,5} : Finset ℕ)
      2 40 7 (fun q : ℕ => 2)
    all_goals decide +kernel
  have n60 (inc : (∅ : Finset ℕ)⊆Q)
      (ban : Disjoint Q ({3,5,7,11,17,23,43,67,83,257,331,661} : Finset ℕ)) : False := by
    by_cases hQ : 31∈Q
    · apply n61 ?_ ban
      rw [show ({31} : Finset ℕ)=insert 31 (∅ : Finset ℕ) by decide]
      exact insert_subset_iff.mpr ⟨hQ,inc⟩
    · apply n70 inc
      rw [show ({3,5,7,11,17,23,31,43,67,83,257,331,661} : Finset ℕ)=insert 31 ({3,5,7,11,17,23,43,67,83,257,331,661} : Finset ℕ) by decide]
      exact disjoint_insert_right.mpr ⟨hQ,ban⟩
  by_cases hQ : 23∈Q
  · apply n1 ?_ ban
    rw [show ({23} : Finset ℕ)=insert 23 (∅ : Finset ℕ) by decide]
    exact insert_subset_iff.mpr ⟨hQ,inc⟩
  · apply n60 inc
    rw [show ({3,5,7,11,17,23,43,67,83,257,331,661} : Finset ℕ)=insert 23 ({3,5,7,11,17,43,67,83,257,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨hQ,ban⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem exclusion {Q : Finset ℕ} (h : ((∀p∈Q,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈Q,(p+1).factorization 3)≤2) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈Q) ∧ (∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈Q,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (9/8-1/(2:ℚ)^50≤(∏p∈Q,(((p:ℚ)+1)/p))) ∧ ((∏p∈Q,(((p:ℚ)+1)/p))≤9/8+1/(2:ℚ)^50)))
    (inc : (∅ : Finset ℕ)⊆Q) (ban : Disjoint Q ({3,5,7,11,17,43,67,83,257,331,661} : Finset ℕ)) : False := n0 h inc ban
end ElevenEightLateTwoImpossible
namespace ElevenEight
open Finset

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem five_if_member {a S : ℕ} {R T : Finset ℕ} (h : ((∀p∈R,p.Prime ∧ p≠2 ∧ p≠3) ∧ (Disjoint R ({3,7,11,17,43,67,83,257,331,661} : Finset ℕ)) ∧ (5∈R) ∧ (S*257=2^a+1) ∧ (S*2^18*(∏p∈R,(p+1))=2^(a+1)*3^6*(∏p∈R,p)) ∧ ((∑p∈R,(p+1).factorization 3)≤6)))
    (sub : T⊆R) (five : 5∈T) : (6/5 : ℚ)≤(fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) T := by
  have f := amount_mono (show ({5}:Finset ℕ)⊆T by simpa using five) (fun p hp => (h.1 p (sub hp)).1.pos)
  rw [show (fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) ({5}:Finset ℕ)=6/5 by decide +kernel] at f
  exact f

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem first_witnesses {T : Finset ℕ} (v : ((∀p∈T,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈T,(p+1).factorization 3)≤2) ∧ (∀p∈T,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈T) ∧ (∀q∈T,∀p∈T,∀r∈T,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈T,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (2313/2048-1/(2:ℚ)^50≤(∏p∈T,(((p:ℚ)+1)/p))) ∧ ((∏p∈T,(((p:ℚ)+1)/p))≤2313/2048+1/(2:ℚ)^50)))
    (forbid : Disjoint T (insert 5 ({3,7,11,17,43,67,83,257,331,661} : Finset ℕ))) : ({23,31,47,8191}:Finset ℕ)⊆T := by
  have demand (q : ℕ) (reject : Disjoint T (insert q (insert 5 ({3,7,11,17,43,67,83,257,331,661} : Finset ℕ))) → False) : q∈T := by
    by_contra out
    exact reject (disjoint_insert_right.mpr ⟨out,forbid⟩)
  have h23 := demand 23 (fun bad => ElevenEightFirstNeeds23.exclusion v (empty_subset _) (by
    rwa [show ({3,5,7,11,17,23,43,67,83,257,331,661}:Finset ℕ)=insert 23 (insert 5 ({3,7,11,17,43,67,83,257,331,661} : Finset ℕ)) by decide]))
  have h31 := demand 31 (fun bad => ElevenEightFirstNeeds31.exclusion v (empty_subset _) (by
    rwa [show ({3,5,7,11,17,31,43,67,83,257,331,661}:Finset ℕ)=insert 31 (insert 5 ({3,7,11,17,43,67,83,257,331,661} : Finset ℕ)) by decide]))
  have h47 := demand 47 (fun bad => ElevenEightFirstNeeds47.exclusion v (empty_subset _) (by
    rwa [show ({3,5,7,11,17,43,47,67,83,257,331,661}:Finset ℕ)=insert 47 (insert 5 ({3,7,11,17,43,67,83,257,331,661} : Finset ℕ)) by decide]))
  have h8191 := demand 8191 (fun bad => ElevenEightFirstNeeds8191.exclusion v (empty_subset _) (by
    rwa [show ({3,5,7,11,17,43,67,83,257,331,661,8191}:Finset ℕ)=insert 8191 (insert 5 ({3,7,11,17,43,67,83,257,331,661} : Finset ℕ)) by decide]))
  simp [insert_subset_iff,h23,h31,h47,h8191]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- If a nontrivial odd multiplier is split after its first odd factor, every
successor divisible by three belongs to the first geometric component. -/
theorem second_free {a S C D u v : ℕ} {R T U : Finset ℕ} (h : ((∀p∈R,p.Prime ∧ p≠2 ∧ p≠3) ∧ (Disjoint R ({3,7,11,17,43,67,83,257,331,661} : Finset ℕ)) ∧ (5∈R) ∧ (S*257=2^a+1) ∧ (S*2^18*(∏p∈R,(p+1))=2^(a+1)*3^6*(∏p∈R,p)) ∧ ((∑p∈R,(p+1).factorization 3)≤6)))
    (ct : ((T⊆R) ∧ (∀q∈R,q∣S → (q∈T ↔ q∣C)) ∧ (∀q∈R,∀r∈R,q∣r+1 → (q∈T ↔ r∈T)) ∧ (∀q∈T,q∣C ∨ ∃r∈T,q∣r+1))) (du : ((U⊆R) ∧ (∀q∈R,q∣S → (q∈U ↔ q∣D)) ∧ (∀q∈R,∀r∈R,q∣r+1 → (q∈U ↔ r∈U)) ∧ (∀q∈U,q∣D ∨ ∃r∈U,q∣r+1))) (src : C*D=S) (no3 : ¬3∣S)
    (hu : 7≤u) (hv : 2≤v)
    (base : C*(2^8+1)=2^(8*u)+1) (tail : D*(2^(8*u)+1)=2^((8*u)*v)+1) :
    (fun T : Finset ℕ => ∑p∈T,(p+1).factorization 3) U=0 := by
  classical
  have cs : C∣S := src ▸ dvd_mul_right C D
  have ds : D∣S := src ▸ dvd_mul_left D C
  have cd : C*D∣S := src ▸ dvd_refl _
  have apart := piece_apart h ct du cd
  have cover := piece_cover h ct du src
  have cap : (fun T : Finset ℕ => ∑p∈T,(p+1).factorization 3) T + (fun T : Finset ℕ => ∑p∈T,(p+1).factorization 3) U ≤6 := by
    have merge : (fun T : Finset ℕ => ∑p∈T,(p+1).factorization 3) (T∪U)=(fun T : Finset ℕ => ∑p∈T,(p+1).factorization 3) T+(fun T : Finset ℕ => ∑p∈T,(p+1).factorization 3) U :=
      sum_union apart
    rw [←merge,cover]
    exact h.2.2.2.2.2
  have firstPays : (fun T : Finset ℕ => ∑p∈T,(p+1).factorization 3) T≠0 := by
    intro zero
    have mem := free_mersenne h ct cs no3 (by decide : Even 8) (by decide) (show 2≤u by omega) base zero
    exact (by decide : ¬Nat.Prime (2^(8+1)-1)) (h.1 _ (ct.1 mem)).1
  obtain ⟨t,valT⟩ := piece_numeric h ct cs no3
  obtain ⟨t',valU⟩ := piece_numeric h du ds no3
  obtain ⟨pT,closedT,uniqueT,squareT,loT,hiT,costT⟩ := piece_properties h ct
  obtain ⟨pU,closedU,uniqueU,squareU,loU,hiU,costU⟩ := piece_properties h du
  obtain ⟨vsT,smallT,twoT,_⟩ := charge_cases (by decide : 8≤8) (show 2≤u by omega) base loT hiT costT valT
  obtain ⟨vsU,smallU,twoU,fourU⟩ := charge_cases (by omega : 8≤8*u) hv tail loU hiU costU valU
  have absentT : Disjoint T ({3,7,11,17,43,67,83,257,331,661} : Finset ℕ) := h.2.1.mono_left ct.1
  have absentU : Disjoint U ({3,7,11,17,43,67,83,257,331,661} : Finset ℕ) := h.2.1.mono_left du.1
  have hiT' : (fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) T≤2 := hiT.trans (by norm_num)
  have hiU' : (fun T : Finset ℕ => ∏p∈T,(((p:ℚ)+1)/p)) U≤2 := hiU.trans (by norm_num)
  have cheaper : (fun T : Finset ℕ => ∑p∈T,(p+1).factorization 3) U≠2 := by
    intro two
    have wins := later_window (by omega : 51≤8*u) hv loU hiU' (by norm_num : (0:ℚ)≤9/8) (by norm_num) tail (twoU two)
    have inp : ((∀p∈U,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈U,(p+1).factorization 3)≤2) ∧ (∀p∈U,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈U) ∧ (∀q∈U,∀p∈U,∀r∈U,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈U,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (9/8-1/(2:ℚ)^50≤(∏p∈U,(((p:ℚ)+1)/p))) ∧ ((∏p∈U,(((p:ℚ)+1)/p))≤9/8+1/(2:ℚ)^50)) :=
      ⟨pU,two.le,closedU,uniqueU,squareU,wins.1,wins.2⟩
    have no5 : 5∉U := by
      intro inside
      have below := smallU two
      have above := five_if_member h du.1 inside
      linarith
    apply ElevenEightLateTwoImpossible.exclusion inp (empty_subset _)
    rw [show ({3,5,7,11,17,43,67,83,257,331,661}:Finset ℕ)=insert 5 ({3,7,11,17,43,67,83,257,331,661} : Finset ℕ) by decide]
    exact disjoint_insert_right.mpr ⟨no5,absentU⟩
  by_contra bad
  have secondFour : (fun T : Finset ℕ => ∑p∈T,(p+1).factorization 3) U=4 := by omega
  have firstTwo : (fun T : Finset ℕ => ∑p∈T,(p+1).factorization 3) T=2 := by omega
  have wins := first_two_window hu loT hiT' base (twoT firstTwo)
  have inp : ((∀p∈T,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈T,(p+1).factorization 3)≤2) ∧ (∀p∈T,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈T) ∧ (∀q∈T,∀p∈T,∀r∈T,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈T,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (2313/2048-1/(2:ℚ)^50≤(∏p∈T,(((p:ℚ)+1)/p))) ∧ ((∏p∈T,(((p:ℚ)+1)/p))≤2313/2048+1/(2:ℚ)^50)) :=
    ⟨pT,firstTwo.le,closedT,uniqueT,squareT,wins.1,wins.2⟩
  have no5 : 5∉T := by
    intro inside
    have below := smallT firstTwo
    have above := five_if_member h ct.1 inside
    linarith
  have picked := first_witnesses inp (disjoint_insert_right.mpr ⟨no5,absentT⟩)
  have fiveU : 5∈U := (mem_union.mp (show 5∈T∪U from cover ▸ h.2.2.1)).resolve_left no5
  have won := later_window (by omega : 51≤8*u) hv loU hiU' (by norm_num : (0:ℚ)≤81/64) (by norm_num) tail (fourU secondFour)
  have inpU : ((∀p∈U,p.Prime ∧ p≠2 ∧ p≠3) ∧ ((∑p∈U,(p+1).factorization 3)≤4) ∧ (∀p∈U,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → q∈U) ∧ (∀q∈U,∀p∈U,∀r∈U,q∣p+1 → q∣r+1 → p=r) ∧ (∀p∈U,∀q,q.Prime → q≠2 → q≠3 → q∣p+1 → ¬q^2∣p+1) ∧ (81/64-1/(2:ℚ)^50≤(∏p∈U,(((p:ℚ)+1)/p))) ∧ ((∏p∈U,(((p:ℚ)+1)/p))≤81/64+1/(2:ℚ)^50)) :=
    ⟨pU,secondFour.le,closedU,uniqueU,squareU,won.1,won.2⟩
  apply ElevenEightLaterNeedsOne.exclusion inpU (by simpa using fiveU)
  rw [show ({3,7,11,17,23,31,43,47,67,83,257,331,661,8191}:Finset ℕ)=({3,7,11,17,43,67,83,257,331,661} : Finset ℕ)∪{23,31,47,8191} by decide]
  exact disjoint_union_right.mpr ⟨absentU,apart.symm.mono_right picked⟩

end ElevenEight


namespace ElevenEight


set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem geometric_dvd (b : ℕ) {u : ℕ} (odd : Odd u) : 2^b+1 ∣ 2^(b*u)+1 := by
  simpa only [one_pow,←pow_mul] using Odd.nat_add_dvd_pow_add_pow (2^b) 1 odd

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem initial_form {p : ℕ} (odd : Odd p) : (fun u : ℕ => (2^(8*u)+1)/257) p*(2^8+1)=2^(8*p)+1 := by
  exact Nat.div_mul_cancel (geometric_dvd 8 odd)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem split_shapes {a S u v : ℕ} (au : a=8*(u*v)) (ou : Odd u) (ov : Odd v)
    (ss : S*257=2^a+1) : ∃D,(fun u : ℕ => (2^(8*u)+1)/257) u * D=S ∧
    D*(2^(8*u)+1)=2^((8*u)*v)+1 := by
  obtain ⟨D,form⟩ := geometric_dvd (8*u) ov
  have d : D*(2^(8*u)+1)=2^((8*u)*v)+1 := (Nat.mul_comm _ _).trans form.symm
  have c := initial_form ou
  change (fun u : ℕ => (2^(8*u)+1)/257) u*257=2^(8*u)+1 at c
  have m : ((fun u : ℕ => (2^(8*u)+1)/257) u*D)*257=S*257 := by
    calc ((fun u : ℕ => (2^(8*u)+1)/257) u*D)*257=D*((fun u : ℕ => (2^(8*u)+1)/257) u*257) := by ring
         _=D*(2^(8*u)+1) := by rw [c]
         _=2^((8*u)*v)+1 := d
         _=S*257 := by rw [ss,au,Nat.mul_assoc]
  exact ⟨D,Nat.eq_of_mul_eq_mul_right (by decide : 0<257) m,d⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- Two different odd prime multipliers have no common normalized root except possibly 257. -/
theorem initial_coprime {p q S : ℕ} (pp : p.Prime) (qp : q.Prime) (different : p≠q)
    (po : Odd p) (qo : Odd q) (ps : (fun u : ℕ => (2^(8*u)+1)/257) p∣S) (no257 : ¬257∣S) :
    ((fun u : ℕ => (2^(8*u)+1)/257) p).Coprime ((fun u : ℕ => (2^(8*u)+1)/257) q) := by
  apply Nat.coprime_of_dvd
  intro r rp pd qd
  let x : ZMod r := -(256:ZMod r)
  have witness (u : ℕ) (odd : Odd u) (d : r∣(fun u : ℕ => (2^(8*u)+1)/257) u) : x^u=1 := by
    have whole : r∣2^(8*u)+1 := (initial_form odd) ▸ d.mul_right (2^8+1)
    have c := (ZMod.natCast_eq_zero_iff _ r).2 whole
    rw [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,pow_mul] at c
    change (-(256:ZMod r))^u=1
    rw [odd.neg_pow]
    norm_num at c
    linear_combination -c
  have ord : orderOf x∣Nat.gcd p q := Nat.dvd_gcd
    (orderOf_dvd_iff_pow_eq_one.mpr (witness p po pd)) (orderOf_dvd_iff_pow_eq_one.mpr (witness q qo qd))
  rw [((Nat.coprime_primes pp qp).mpr different).gcd_eq_one] at ord
  have unit := orderOf_dvd_iff_pow_eq_one.mp ord
  rw [pow_one] at unit
  change -(256:ZMod r)=1 at unit
  have z : ((257:ℕ):ZMod r)=0 := by push_cast; linear_combination -unit
  have dr := (ZMod.natCast_eq_zero_iff _ r).mp z
  have eq : r=257 := (Nat.prime_dvd_prime_iff_eq rp (by norm_num : Nat.Prime 257)).mp dr
  exact no257 (eq ▸ pd.trans ps)

end ElevenEight

namespace ElevenEight
open Finset

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem source_no_three {a s S : ℕ} {R : Finset ℕ} (h : ((∀p∈R,p.Prime ∧ p≠2 ∧ p≠3) ∧ (Disjoint R ({3,7,11,17,43,67,83,257,331,661} : Finset ℕ)) ∧ (5∈R) ∧ (S*257=2^a+1) ∧ (S*2^18*(∏p∈R,(p+1))=2^(a+1)*3^6*(∏p∈R,p)) ∧ ((∑p∈R,(p+1).factorization 3)≤6))) (form : a=8*s) :
    ¬3∣S := by
  intro d
  have all : 3∣2^a+1 := h.2.2.2.1 ▸ d.mul_right 257
  have rem := Nat.mod_eq_zero_of_dvd all
  rw [form,pow_mul,Nat.add_mod,Nat.pow_mod] at rem
  norm_num at rem

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem positive {s : ℕ} (odd : Odd s) : 0<s := by obtain ⟨k,hk⟩:=odd; omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem proper_factor {s d : ℕ} (odd : Odd s) (dv : d∣s) (lt : d<s) :
    ∃v,Odd d ∧ Odd v ∧ 2≤v ∧ s=d*v := by
  obtain ⟨v,hv⟩ := dv
  obtain ⟨od,ov⟩ := Nat.odd_mul.mp (hv ▸ odd)
  have vp := positive ov
  have vn : v≠1 := by rintro rfl; simp_all
  exact ⟨v,od,ov,by omega,hv⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- Every proper odd factor of the multiplier, once it is at least seven,
captures five in its own (fun u : ℕ => (2^(8*u)+1)/257) forest and forces a Mersenne prime. -/
theorem proper_source {a s S u : ℕ} {R : Finset ℕ} (h : ((∀p∈R,p.Prime ∧ p≠2 ∧ p≠3) ∧ (Disjoint R ({3,7,11,17,43,67,83,257,331,661} : Finset ℕ)) ∧ (5∈R) ∧ (S*257=2^a+1) ∧ (S*2^18*(∏p∈R,(p+1))=2^(a+1)*3^6*(∏p∈R,p)) ∧ ((∑p∈R,(p+1).factorization 3)≤6))) (form : a=8*s)
    (odd : Odd s) (dv : u∣s) (lt : u<s) (large : 7≤u) :
    ∃T,((T⊆R) ∧ (∀q∈R,q∣S → (q∈T ↔ q∣((fun u : ℕ => (2^(8*u)+1)/257) u))) ∧ (∀q∈R,∀r∈R,q∣r+1 → (q∈T ↔ r∈T)) ∧ (∀q∈T,q∣((fun u : ℕ => (2^(8*u)+1)/257) u) ∨ ∃r∈T,q∣r+1)) ∧ 5∈T ∧ (2^(8*u+1)-1).Prime := by
  obtain ⟨v,ou,ov,v2,sv⟩ := proper_factor odd dv lt
  have au : a=8*(u*v) := form.trans (congrArg (fun y=>8*y) sv)
  obtain ⟨D,src,tail⟩ := split_shapes au ou ov h.2.2.2.1
  have cs : (fun u : ℕ => (2^(8*u)+1)/257) u∣S := src ▸ dvd_mul_right _ _
  have ds : D∣S := src ▸ dvd_mul_left _ _
  obtain ⟨T,ct⟩ := piece_exists h cs
  obtain ⟨U,du⟩ := piece_exists h ds
  have n3 := source_no_three h form
  have free := second_free h ct du src n3 large v2 (initial_form ou) tail
  have no5 : 5∉U := by
    intro inside
    have part := Finset.single_le_sum (f:=fun x : ℕ => (x+1).factorization 3) (fun i _ => Nat.zero_le _) inside
    change (5+1:ℕ).factorization 3≤(fun T : Finset ℕ => ∑p∈T,(p+1).factorization 3) U at part
    rw [free,show (5+1:ℕ).factorization 3=1 by decide +kernel] at part
    omega
  have all := piece_cover h ct du src
  have fiveT := (mem_union.mp (show 5∈T∪U from all ▸ h.2.2.1)).resolve_right no5
  have evenB : Even (8*u) := ⟨4*u,by omega⟩
  have mp := free_mersenne h du ds n3 evenB (by omega) v2 tail free
  exact ⟨T,ct,fiveT,(h.1 _ (du.1 mp)).1⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem no_257 {a S : ℕ} {R : Finset ℕ} (h : ((∀p∈R,p.Prime ∧ p≠2 ∧ p≠3) ∧ (Disjoint R ({3,7,11,17,43,67,83,257,331,661} : Finset ℕ)) ∧ (5∈R) ∧ (S*257=2^a+1) ∧ (S*2^18*(∏p∈R,(p+1))=2^(a+1)*3^6*(∏p∈R,p)) ∧ ((∑p∈R,(p+1).factorization 3)≤6))) : ¬257∣S := by
  intro d
  exact disjoint_left.mp h.2.1 ((forest_rules h).1 257 (by decide) (by decide) (by decide) d) (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem unique_multiplier_prime {a s S p q : ℕ} {R : Finset ℕ} (h : ((∀p∈R,p.Prime ∧ p≠2 ∧ p≠3) ∧ (Disjoint R ({3,7,11,17,43,67,83,257,331,661} : Finset ℕ)) ∧ (5∈R) ∧ (S*257=2^a+1) ∧ (S*2^18*(∏p∈R,(p+1))=2^(a+1)*3^6*(∏p∈R,p)) ∧ ((∑p∈R,(p+1).factorization 3)≤6)))
    (form : a=8*s) (odd : Odd s) (pp : p.Prime) (qp : q.Prime) (pd : p∣s) (qd : q∣s)
    (psize : 7≤p) (qsize : 7≤q) : p=q := by
  by_contra diff
  have pos := positive odd
  have psm : p<s := lt_of_le_of_ne (Nat.le_of_dvd pos pd)
    (fun eq => diff ((Nat.prime_dvd_prime_iff_eq qp pp).mp (eq ▸ qd)).symm)
  have qsm : q<s := lt_of_le_of_ne (Nat.le_of_dvd pos qd)
    (fun eq => diff ((Nat.prime_dvd_prime_iff_eq pp qp).mp (eq ▸ pd)))
  obtain ⟨T,ct,fiveT,_⟩ := proper_source h form odd pd psm psize
  obtain ⟨U,du,fiveU,_⟩ := proper_source h form odd qd qsm qsize
  have dS (w : ℕ) (wd : w∣s) : (fun u : ℕ => (2^(8*u)+1)/257) w∣S := by
    obtain ⟨v,hv⟩ := wd
    obtain ⟨ow,ov⟩:=Nat.odd_mul.mp (hv ▸ odd)
    obtain ⟨D,src,_⟩:=split_shapes (form.trans (congrArg (fun y=>8*y) hv)) ow ov h.2.2.2.1
    exact src ▸ dvd_mul_right _ _
  have pc := dS p pd
  have qc := dS q qd
  have cop := initial_coprime pp qp diff (pp.odd_of_ne_two (by omega)) (qp.odd_of_ne_two (by omega)) pc (no_257 h)
  have dis := piece_apart h ct du (cop.mul_dvd_of_dvd_of_dvd pc qc)
  exact disjoint_left.mp dis fiveT fiveU

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem divisible_three_sq {p : ℕ} (pp : p.Prime) (large : 7≤p) : 3∣8*p^2+1 := by
  have notD : ¬3∣p := fun d => (show 3≠p by omega) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp d)
  have rem : p%3=1 ∨ p%3=2 := by
    have r := Nat.mod_lt p (by decide : 0<3)
    have n := fun d => notD (Nat.dvd_of_mod_eq_zero d)
    omega
  apply Nat.dvd_of_mod_eq_zero
  rcases rem with r|r <;> norm_num [Nat.add_mod,Nat.mul_mod,pow_two,r]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem no_prime_cube {a s S p : ℕ} {R : Finset ℕ} (h : ((∀p∈R,p.Prime ∧ p≠2 ∧ p≠3) ∧ (Disjoint R ({3,7,11,17,43,67,83,257,331,661} : Finset ℕ)) ∧ (5∈R) ∧ (S*257=2^a+1) ∧ (S*2^18*(∏p∈R,(p+1))=2^(a+1)*3^6*(∏p∈R,p)) ∧ ((∑p∈R,(p+1).factorization 3)≤6)))
    (form : a=8*s) (odd : Odd s) (pp : p.Prime) (large : 7≤p) : ¬p^3∣s := by
  intro d
  have spo := positive odd
  have psq : p^2∣s := (pow_dvd_pow p (by decide : 2≤3)).trans d
  have aa : p^2<s := lt_of_lt_of_le (by
    calc p^2 < p^2*p := by simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left pp.one_lt (show 0<p^2 by positivity)
      _ = p^3 := by ring) (Nat.le_of_dvd spo d)
  have big : 7≤p^2 := by nlinarith only [large,pp.two_le]
  obtain ⟨_,_,_,mers⟩ := proper_source h form odd psq aa big
  exact ForestMersenneTail.exceptional_composite (by nlinarith only [big] : 3≤8*p^2) (divisible_three_sq pp large) mers

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- The eight-modulo-sixteen multiplier above one is prime, or is the square
of a prime congruent to two modulo three. In the square case there is a
further explicitly forced Mersenne prime. -/
theorem multiplier_shape {a s S : ℕ} {R : Finset ℕ} (h : ((∀p∈R,p.Prime ∧ p≠2 ∧ p≠3) ∧ (Disjoint R ({3,7,11,17,43,67,83,257,331,661} : Finset ℕ)) ∧ (5∈R) ∧ (S*257=2^a+1) ∧ (S*2^18*(∏p∈R,(p+1))=2^(a+1)*3^6*(∏p∈R,p)) ∧ ((∑p∈R,(p+1).factorization 3)≤6))) (form : a=8*s)
    (odd : Odd s) (large : ∀p,p.Prime → p∣s → 7≤p) :
    s=1 ∨ s.Prime ∨ ∃p,p.Prime ∧ p%3=2 ∧ s=p^2 ∧ (2^(8*p+1)-1).Prime := by
  classical
  by_cases one : s=1
  · exact Or.inl one
  let p:=s.minFac
  have pp : p.Prime := Nat.minFac_prime one
  have pd : p∣s := Nat.minFac_dvd s
  have pl := large p pp pd
  have sn := (positive odd).ne'
  have factors : s.primeFactors={p} := by
    ext r
    rw [mem_singleton]
    constructor
    · intro rf
      have rp := Nat.prime_of_mem_primeFactors rf
      have rd := Nat.dvd_of_mem_primeFactors rf
      exact unique_multiplier_prime h form odd rp pp rd pd (large r rp rd) pl
    · rintro rfl
      exact Nat.mem_primeFactors.mpr ⟨pp,pd,sn⟩
  have eq := Nat.prod_primeFactors_pow_factorization sn
  rw [factors,prod_singleton] at eq
  have small : Nat.factorization s p < (3:ℕ) := by
    by_contra! three
    exact no_prime_cube h form odd pp pl ((pp.pow_dvd_iff_le_factorization sn).mpr three)
  have pos := pp.factorization_pos_of_dvd sn pd
  have cases : s.factorization p=1 ∨ s.factorization p=2 := by omega
  rcases cases with oneVal|twoVal
  · rw [oneVal,pow_one] at eq
    exact Or.inr (Or.inl (eq ▸ pp))
  · rw [twoVal] at eq
    have lt : p<s := by rw [eq]; nlinarith only [pl,pp.two_le]
    obtain ⟨_,_,_,mp⟩ := proper_source h form odd pd lt pl
    have not1 : p%3≠1 := by
      intro m
      have div : 3∣8*p+1 := Nat.dvd_of_mod_eq_zero (by norm_num [Nat.add_mod,Nat.mul_mod,m])
      exact ForestMersenneTail.exceptional_composite (by omega : 3≤8*p) div mp
    have not0 : p%3≠0 := fun m => (show 3≠p by omega)
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp (Nat.dvd_of_mod_eq_zero m))
    have res : p%3=2 := by have := Nat.mod_lt p (by decide : 0<3); omega
    exact Or.inr (Or.inr ⟨p,pp,res,eq,mp⟩)

end ElevenEight

/- The five-divisor theorem is from the published exponent-eleven leaf argument, crediting the canonical normalizations and Graham's leaf product. -/
namespace EightPublicFive

open Finset

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma small_roots : ∀ q : Fin 139, q.val.Prime → q.val ≠ 2 → q.val ≠ 5 → q.val ≠ 17 →
    3 ∣ q.val + 1 → (∀ r ∈ (q.val+1).primeFactors, r = 2 ∨ r = 3) →
    q.val = 11 ∨ q.val = 23 ∨ q.val = 47 ∨ q.val = 53 ∨ q.val = 71 ∨ q.val = 107 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private lemma regular_leaf {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (h5 : q ≠ 5) (h17 : q ≠ 17)
    (h3 : 3 ∣ q+1) (hs : ∀ r ∈ (q+1).primeFactors, r = 2 ∨ r = 3)
    (a : q ≠ 11) (b : q ≠ 23) (c : q ≠ 47) :
    ((q:ℚ)+1)/(q-1:ℚ) ≤ (70/69:ℚ)^((q+1).factorization 3) := by
  by_cases hbig : 139 ≤ q
  · have hq' : (139:ℚ) ≤ q := by exact_mod_cast hbig
    have hv := (show Nat.Prime 3 by decide).factorization_pos_of_dvd (by omega) h3
    calc _ ≤ 70/69 := by apply (div_le_iff₀ (by linarith : (0:ℚ) < q-1)).mpr; linarith
         _ = (70/69:ℚ)^1 := by ring
         _ ≤ _ := pow_le_pow_right₀ (by norm_num) hv
  · have h := small_roots ⟨q,by omega⟩ hq h2 h5 h17 h3 hs
    change q = 11 ∨ q = 23 ∨ q = 47 ∨ q = 53 ∨ q = 71 ∨ q = 107 at h
    rcases h with h | h | h | rfl | rfl | rfl
    · contradiction
    · contradiction
    · contradiction
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- The eight available factors of three pay for all non-Mersenne leaves. The
three small leaves have individual corrections to the common per-factor charge. -/
theorem three_leaf_bound (S : Finset ℕ)
    (roots : ∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ q ≠ 5 ∧ q ≠ 17 ∧ 3 ∣ q+1 ∧
      ∀ r ∈ (q+1).primeFactors, r=2 ∨ r=3)
    (budget : ∑ q ∈ S, (q+1).factorization 3 ≤ 8) :
    ∏ q ∈ S, (((q:ℚ)+1)/(q-1:ℚ)) ≤ (12/10:ℚ)*(24/22)*(48/46)*(70/69)^5 := by
  let t : ℚ := 70/69
  let v (q : ℕ) := (q+1).factorization 3
  let correction (p : ℕ) : ℚ := (((p:ℚ)+1)/(p-1:ℚ))/t
  have hunit : 1 ≤ t := by norm_num [t]
  have hfix : ∀ p ∈ ({11,23,47} : Finset ℕ), 1 ≤ correction p := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num [correction,t]
  have hq (q : ℕ) (hq : q ∈ S) : (((q:ℚ)+1)/(q-1:ℚ)) ≤
      t^(v q)*(if q=11 then correction 11 else 1)*(if q=23 then correction 23 else 1)*
        (if q=47 then correction 47 else 1) := by
    obtain ⟨hp,h2,h5,h17,h3,hs⟩ := roots q hq
    by_cases a : q=11
    · subst q; decide +kernel
    by_cases b : q=23
    · subst q; decide +kernel
    by_cases c : q=47
    · subst q; decide +kernel
    simpa [a,b,c] using regular_leaf hp h2 h5 h17 h3 hs a b c
  have factor (p : ℕ) (hp : p ∈ ({11,23,47} : Finset ℕ)) :
      (∏ q ∈ S, if q=p then correction p else 1) ≤ correction p := by
    rw [prod_ite_eq']
    split <;> first | exact le_rfl | exact hfix p hp
  have ha := factor 11 (by decide)
  have hb := factor 23 (by decide)
  have hc := factor 47 (by decide)
  have hsum : (∏ q ∈ S, t^(v q)) ≤ t^8 := by rw [prod_pow_eq_pow_sum]; exact pow_le_pow_right₀ hunit budget
  have posB (q : ℕ) (h : q ∈ S) : 0 ≤ (((q:ℚ)+1)/(q-1:ℚ)) := by
    obtain ⟨hp,h2,h5,h17,h3,hs⟩ := roots q h
    have pos : (2:ℚ) ≤ q := by exact_mod_cast hp.two_le
    exact div_nonneg (by linarith) (by linarith)
  have bound := Finset.prod_le_prod posB hq
  simp only [prod_mul_distrib] at bound
  have pos (p : ℕ) (hp : p ∈ ({11,23,47} : Finset ℕ)) : 0 ≤ ∏ q ∈ S, if q=p then correction p else 1 := by
    apply prod_nonneg; intro x hx; split <;> first | exact (zero_le_one.trans (hfix p hp)) | norm_num
  have p11 := pos 11 (by decide)
  have p23 := pos 23 (by decide)
  have p47 := pos 47 (by decide)
  have pT : 0 ≤ ∏ q ∈ S, t^(v q) := prod_nonneg fun _ _ => pow_nonneg (zero_le_one.trans hunit) _
  calc _ ≤ _ := bound
       _ ≤ t^8*correction 11*correction 23*correction 47 := by gcongr
       _ = _ := by norm_num [t,correction]

end EightPublicFive

/- Graham's leaf products after stripping the forced factors of the exponent-eleven balance. -/

namespace EightPublicFive

open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem three_budget {a : ℕ} {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 3)
    (E : (2^a+1)*8192*∏ p ∈ Q,(p+1) = 2^(a+1)*6561*∏ p ∈ Q,p) :
    ∑ q ∈ Q,(q+1).factorization 3 ≤ 8 := by
  have dn : (∏ p ∈ Q, (p+1)) ∣ 2^(a+1)*6561*∏ p ∈ Q,p := E ▸ dvd_mul_left _ _
  have hnq : ∀ p ∈ Q, p ≠ 0 := fun p hp => (hQ p hp).1.ne_zero
  have hnp : (∏ p ∈ Q, p) ≠ 0 := prod_ne_zero_iff.mpr hnq
  have hd : ∀ p ∈ Q, p+1 ≠ 0 := fun p _ => by omega
  have v := (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr hd) (by positivity)).mpr dn 3
  have hq0 (q : ℕ) (hq : q ∈ Q) : q.factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h => (hQ q hq).2 ((Nat.prime_dvd_prime_iff_eq
      (show Nat.Prime 3 by decide) (hQ q hq).1).mp h).symm)
  have htwo : (2^(a+1)).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => (by decide : ¬3 ∣ 2) ((show Nat.Prime 3 by decide).dvd_of_dvd_pow h))
  have hkernel : Nat.factorization 6561 3 = 8 := by decide +kernel
  rw [Nat.factorization_prod_apply hd,Nat.factorization_mul (by positivity) hnp,
      Nat.factorization_mul (by positivity) (by decide), Finsupp.add_apply, Finsupp.add_apply,
      Nat.factorization_prod_apply hnq, htwo, hkernel] at v
  have hz : ∑ q ∈ Q, q.factorization 3 = 0 := sum_eq_zero hq0
  simpa [hz] using v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- The stripped factor 8192 guarantees that the two-adic exponent is at least twelve. -/
theorem twelve_after_strip {a : ℕ} {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2)
    (E : (2^a+1)*8192*∏ p ∈ Q,(p+1) = 2^(a+1)*6561*∏ p ∈ Q,p) : 12 ≤ a := by
  have dn : 8192 ∣ 2^(a+1)*6561*∏ p ∈ Q,p := by
    rw [← E]
    exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
  have hnq : ∀ p ∈ Q, p ≠ 0 := fun p hp => (hQ p hp).1.ne_zero
  have hnp : (∏ p ∈ Q, p) ≠ 0 := prod_ne_zero_iff.mpr hnq
  have v := (Nat.factorization_le_iff_dvd (by decide : 8192 ≠ 0) (by positivity)).mpr dn 2
  have hq0 (q : ℕ) (hq : q ∈ Q) : q.factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h => (hQ q hq).2
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hQ q hq).1).mp h).symm)
  have hz : ∑ q ∈ Q, q.factorization 2 = 0 := sum_eq_zero hq0
  have hu : Nat.factorization 8192 2 = 13 := by decide +kernel
  have hv : Nat.factorization 6561 2 = 0 := by decide +kernel
  rw [hu,Nat.factorization_mul (by positivity) hnp,Nat.factorization_mul (by positivity)
    (by decide),Finsupp.add_apply,Finsupp.add_apply,Nat.factorization_pow_self Nat.prime_two,
    hv,Nat.factorization_prod_apply hnq,hz] at v
  omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- Every admissible balanced kernel after stripping the six forced primes must contain five. -/
theorem five_after_strip {a : ℕ} {Q : Finset ℕ} (ha : 10 ≤ a)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 7 ∧ q ≠ 17)
    (E : (2^a+1)*8192*∏ p ∈ Q,(p+1) = 2^(a+1)*6561*∏ p ∈ Q,p) : 5 ∈ Q := by
  classical
  by_contra h5
  let β (p : ℕ) : ℚ := if p = 3 ∨ p = 7 then 1 else ((p:ℚ)+1)/(p-1:ℚ)
  have eqB (p : ℕ) (hp : p ∈ Q) : β p = ((p:ℚ)+1)/(p-1:ℚ) := by
    simp [β,(hQ p hp).2.2.1,(hQ p hp).2.2.2.1]
  have hb (p : ℕ) (hp : p ∈ Q) : 1+1/(p:ℚ) ≤ β p ∧ β p ≤ ((p:ℚ)+1)/(p-1:ℚ) := by
    rw [eqB p hp]
    exact ⟨one_add_le_B (hQ p hp).1.two_le,le_rfl⟩
  have bk := prime_dvd_prime_pow (e:=8) (show Nat.Prime 3 by decide)
  change ∀ c, c.Prime → c ∣ 6561 → c ∈ ({3} : Finset ℕ) at bk
  obtain ⟨L,hL,leaf,main⟩ := master_gen (fun p hp => ⟨(hQ p hp).1,(hQ p hp).2.1⟩) bk (by decide) E β hb
    (fun _ _ c hc _ _ hbad => False.elim (hbad (eqB c hc)))
  let T := L.filter (fun q => 3 ∣ q+1)
  let M := L.filter (fun q => ¬3 ∣ q+1)
  have hm (q : ℕ) (hq : q ∈ M) : ∃ i, q+1=2^i := by
    obtain ⟨hql,hnd⟩ := mem_filter.mp hq
    apply two_pow_of_no_odd_prime
    intro c hcp hc2 hc
    exact hnd ((mem_singleton.mp (leaf q hql c hcp hc2 hc)) ▸ hc)
  have mB := mersenne_bound β M (fun q h => (hQ q (hL (mem_filter.mp h).1)).1) hm
    (fun q h => by
      have hq := hL (mem_filter.mp h).1
      have pos : (0:ℚ) ≤ 1 / (q:ℚ) := by positivity
      exact ⟨lt_of_lt_of_le (by linarith) (hb q hq).1, (hb q hq).2⟩)
    (by norm_num [β])
  have sub : T ⊆ Q := (filter_subset _ _).trans hL
  have tb := three_budget (fun q h => ⟨(hQ q h).1,(hQ q h).2.2.1⟩) E
  have sm : ∑ q ∈ T, (q+1).factorization 3 ≤ 8 :=
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)).trans tb
  have bound := three_leaf_bound T (fun q h => by
    have p := hQ q (sub h)
    exact ⟨p.1,p.2.1,fun he => h5 (he ▸ sub h),p.2.2.2.2,(mem_filter.mp h).2,
      fun t ht => or_iff_not_imp_left.mpr (fun ht2 => mem_singleton.mp
        (leaf q (mem_filter.mp h).1 t (Nat.prime_of_mem_primeFactors ht) ht2
          (Nat.dvd_of_mem_primeFactors ht)))⟩) sm
  have tB : ∏ q ∈ T, β q ≤ (12/10:ℚ)*(24/22)*(48/46)*(70/69)^5 := by
    rwa [prod_congr rfl (fun q hq => eqB q (sub hq))]
  have eq : (∏ q ∈ T, β q)*(∏ q ∈ M, β q) = ∏ q ∈ L, β q :=
    prod_filter_mul_prod_filter_not _ _ _
  rw [← eq] at main
  have mpos : 0 ≤ ∏ q ∈ M, β q := prod_nonneg (fun q h => by
    have p := hb q (hL (mem_filter.mp h).1)
    exact (by positivity : (0:ℚ) ≤ 1+1/(q:ℚ)).trans p.1)
  have tpos : 0 ≤ ∏ q ∈ T, β q := prod_nonneg (fun q h =>
    (by positivity : (0:ℚ) ≤ 1+1/(q:ℚ)).trans (hb q (sub h)).1)
  have powlb : (2:ℚ)^10 ≤ (2:ℚ)^a := pow_le_pow_right₀ (by norm_num) ha
  have ap : 1+1/(2:ℚ)^a ≤ 1025/1024 := by
    norm_num at powlb
    rw [le_div_iff₀ (by norm_num)]
    field_simp
    linarith
  have upper := calc
    (1+1/(2:ℚ)^a)*(8192/6561)*((∏ q ∈ T, β q)*(∏ q ∈ M, β q)) ≤
        (1025/1024)*(8192/6561)*(((12/10)*(24/22)*(48/46)*(70/69)^5)*
          ((β 3*β 7*β 31*β 127)*(2048/2047))) := by gcongr
    _ < 2 := by norm_num [β]
  exact (not_lt_of_ge main) upper

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- Five belongs to the odd simple-prime factors in every exponent-eleven balance
after stripping the fixed primes. -/
theorem five_in_simple_primes {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3 : 3 ∉ P)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P, (p+1) = 2^(a+1)*3^11*∏ p ∈ P,p) : 5 ∈ P := by
  obtain ⟨s1, _, _, _, _, _, s7, _⟩ := facts hP
    (prime_dvd_prime_pow (e:=11) (by decide : Nat.Prime 3)) E
  have hF := E1052Strip.forced_fixed s1 s7
  have E' := E1052Strip.strip_eleven hF E
  have lower := twelve_after_strip (fun q hq => hP q (sdiff_subset hq)) E'
  have ha : 10 ≤ a := by omega
  apply (sdiff_subset : P \ {7,17,67,83,331,661} ⊆ P)
  apply five_after_strip ha _ E'
  intro q hq
  obtain ⟨hq,hn⟩ := mem_sdiff.mp hq
  exact ⟨(hP q hq).1, (hP q hq).2, fun e => h3 (e ▸ hq),
    fun e => hn (by simp [e]), fun e => hn (by simp [e])⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- Five divides every unitary-perfect integer in the exponent-eleven case
of the three-adic valuation. -/
theorem five_dvd_unitary (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (he : n.factorization 3 = 11) : 5 ∣ n := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hs
  have h3P : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) := by simp
  rw [he] at E
  rw [ha] at E
  have h5 := five_in_simple_primes hP h3P E
  exact Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp h5).1)

end EightPublicFive

namespace EightPrimeCertificates
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem prime_4278255361 : Nat.Prime 4278255361 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.prime_4278255361
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem prime_2139127681 : Nat.Prime 2139127681 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.prime_2139127681
end EightPrimeCertificates

/- Nine-prime cancellation adapts the merged R1.H3.R2 normalization and @studer's six-prime balance. -/
namespace ElevenEightBridge
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem forced_subset {a : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P,p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^11)*∏ p ∈ P,(p+1) = 2^(a+1)*3^11*∏ p ∈ P,p)
    (h8 : a%16=8) : ({7,17,67,83,331,661,257,43,11} : Finset ℕ) ⊆ P ∧ (∀ p∈P, ¬257 ∣ p+1) := by
  let s := 2*(a/16)+1
  have ha : a=8*s := by dsimp [s]; omega
  have odd : Odd s := ⟨a/16,rfl⟩
  have hd : 257∣2^a+1 := ⟨(fun u : ℕ => (2^(8*u)+1)/257) s,by rw [ha]; exact (ElevenEight.initial_form odd).symm.trans (Nat.mul_comm _ _)⟩
  obtain ⟨child,seed2,_,consumed,_,_,seed3,_⟩ := facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) E
  have p67 := seed3 67 (by norm_num) (by decide) (by decide) (by decide)
  have p661 := seed3 661 (by norm_num) (by decide) (by decide) (by decide)
  have p331 := child 331 (by norm_num) (by decide) (by decide) _ p661 (by decide)
  have p83 := child 83 (by norm_num) (by decide) (by decide) _ p331 (by decide)
  have p7 := child 7 (by norm_num) (by decide) (by decide) _ p83 (by decide)
  have p17 := child 17 (by norm_num) (by decide) (by decide) _ p67 (by decide)
  have p257 := seed2 257 (by norm_num) (by decide) (by decide) hd
  have p43 := child 43 (by norm_num) (by decide) (by decide) _ p257 (by decide)
  have p11 := child 11 (by norm_num) (by decide) (by decide) _ p43 (by decide)
  refine ⟨?_,consumed 257 (by norm_num) (by decide) (by decide) hd⟩
  simp [insert_subset_iff, *]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem saturated_three_budget {a : ℕ} {R : Finset ℕ} (hR : ∀ p ∈ R,p.Prime ∧ p ≠ 3)
    (E : (2^a+1)*2^18*∏ p ∈ R,(p+1) = 2^(a+1)*(3^6*257)*∏ p ∈ R,p) :
    (∑ p ∈ R,(p+1).factorization 3) ≤ 6 := by
  have dn : (∏ p ∈ R,(p+1)) ∣ 2^(a+1)*(3^6*257)*∏ p ∈ R,p := E ▸ dvd_mul_left _ _
  have hnq (p : ℕ) (hp : p ∈ R) := (hR p hp).1.ne_zero
  have hnp : (∏ p ∈ R,p) ≠ 0 := prod_ne_zero_iff.mpr hnq
  have hd (p : ℕ) (_ : p ∈ R) : p+1 ≠ 0 := by omega
  have v := (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr hd) (by positivity)).mpr dn 3
  have hq0 (q : ℕ) (hq : q ∈ R) : q.factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h => (hR q hq).2
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hR q hq).1).mp h).symm)
  have htwo : (2^(a+1)).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h))
  have hz : ∑ q ∈ R, q.factorization 3 = 0 := sum_eq_zero hq0
  rw [Nat.factorization_prod_apply hd, Nat.factorization_mul (by positivity) hnp,
    Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply, Finsupp.add_apply,
    Nat.factorization_prod_apply hnq, show ((3^6*257 : ℕ).factorization 3) = 6 by decide +kernel, htwo, hz] at v
  simpa using v

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem saturated {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 11) (h8 : padicValNat 2 n % 16 = 8) :
    ∃ S R, ((∀p∈R,p.Prime ∧ p≠2 ∧ p≠3) ∧ (Disjoint R ({3,7,11,17,43,67,83,257,331,661} : Finset ℕ)) ∧ (5∈R) ∧ (S*257=2^(padicValNat 2 n)+1) ∧ (S*2^18*(∏p∈R,(p+1))=2^((padicValNat 2 n)+1)*3^6*(∏p∈R,p)) ∧ ((∑p∈R,(p+1).factorization 3)≤6)) := by
  classical
  have hn0 : n ≠ 0 := hn.2.ne'
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have prime := Nat.prime_of_mem_primeFactors hr
    have pos := prime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have small : ¬ 2 ≤ n.factorization r := fun h2 =>
      hr3 ((unique r).mp ⟨prime, hr2, (prime.pow_dvd_iff_le_factorization hn0).mpr h2⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3n,hn0⟩
  obtain ⟨hP,bal⟩ := kernel_balance_one hn h3 (by norm_num) simple
  rw [he, Nat.factorization_def n Nat.prime_two] at bal
  obtain ⟨sub,consumed⟩ := forced_subset hP bal h8
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({3} : Finset ℕ))
  let R := P \ ({7,17,67,83,331,661,257,43,11} : Finset ℕ)
  have hR (p : ℕ) (hp : p ∈ R) : p.Prime ∧ p ≠ 2 ∧ p ∉ insert 3 ({7,17,67,83,331,661,257,43,11} : Finset ℕ) := by
    obtain ⟨mem,rem⟩ := mem_sdiff.mp hp
    refine ⟨(hP p mem).1,(hP p mem).2,?_⟩
    exact fun h => (mem_insert.mp h).elim (fun e => (mem_filter.mp mem).2 (mem_singleton.mpr e)) rem
  have E : (2^(padicValNat 2 n)+1)*2^18*(∏ p ∈ R,(p+1)) =
      2^(padicValNat 2 n+1)*(3^6*257)*(∏ p ∈ R,p) := by
    rw [← prod_sdiff (f:=fun p : ℕ => p+1) sub, ← prod_sdiff (f:=fun p : ℕ => p) sub] at bal
    have num : (∏ p ∈ ({7,17,67,83,331,661,257,43,11} : Finset ℕ),(p+1)) = 24626369560117248 := by decide +kernel
    have den : (∏ p ∈ ({7,17,67,83,331,661,257,43,11} : Finset ℕ),p) = 17600441976049009 := by decide +kernel
    rw [num,den] at bal
    change (2^(padicValNat 2 n)+1)*(1+3^11)*((∏ p ∈ R,(p+1))*24626369560117248) =
      2^(padicValNat 2 n+1)*3^11*((∏ p ∈ R,p)*17600441976049009) at bal
    nlinarith only [bal]

  let a:=padicValNat 2 n
  let s:=2*(a/16)+1
  have ha : a=8*s := by dsimp [s,a] at *; omega
  have odd : Odd s := ⟨a/16,rfl⟩
  let S := (fun u : ℕ => (2^(8*u)+1)/257) s
  have ss : S*257=2^a+1 := by rw [ha]; exact ElevenEight.initial_form odd
  have no3 (p : ℕ) (hp : p∈R) : p≠3 := fun eq => (hR p hp).2.2 (mem_insert.mpr (Or.inl eq))
  refine ⟨S,R,⟨fun p hp => ⟨(hR p hp).1,(hR p hp).2.1,no3 p hp⟩,?_,?_,ss,?_,?_⟩⟩
  · apply disjoint_left.mpr
    intro p hp banned
    exact (hR p hp).2.2 ((show ({3,7,11,17,43,67,83,257,331,661} : Finset ℕ)=insert 3 ({7,17,67,83,331,661,257,43,11}:Finset ℕ) by decide +kernel) ▸ banned)
  · have five := EightPublicFive.five_dvd_unitary n hn unique he
    have prime : 5∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num,five,hn0⟩
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨by decide,prime⟩,by decide⟩,by decide⟩
  · change (2^a+1)*2^18*(∏p∈R,(p+1))=2^(a+1)*(3^6*257)*(∏p∈R,p) at E
    rw [←ss] at E
    nlinarith only [E]
  · exact saturated_three_budget (fun p hp => ⟨(hR p hp).1,no3 p hp⟩) E

end ElevenEightBridge
namespace ElevenEightBridge
open Finset ElevenEight

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem multiplier_primes_large {a s S : ℕ} {R : Finset ℕ} (h : ((∀p∈R,p.Prime ∧ p≠2 ∧ p≠3) ∧ (Disjoint R ({3,7,11,17,43,67,83,257,331,661} : Finset ℕ)) ∧ (5∈R) ∧ (S*257=2^a+1) ∧ (S*2^18*(∏p∈R,(p+1))=2^(a+1)*3^6*(∏p∈R,p)) ∧ ((∑p∈R,(p+1).factorization 3)≤6)))
    (form : a=8*s) (odd : Odd s) : ∀p,p.Prime → p∣s → 7≤p := by
  have normalized (d : ℕ) (dv : d∣s) : (fun u : ℕ => (2^(8*u)+1)/257) d∣S := by
    obtain ⟨v,hv⟩:=dv
    obtain ⟨od,ov⟩:=Nat.odd_mul.mp (hv ▸ odd)
    obtain ⟨D,src,_⟩:=split_shapes (form.trans (congrArg (fun y=>8*y) hv)) od ov h.2.2.2.1
    exact src ▸ dvd_mul_right _ _
  obtain ⟨root,child,_⟩:= forest_rules h
  have not_three : ¬3∣s := by
    intro ds
    have d : 97∣S := (show 97∣(fun u : ℕ => (2^(8*u)+1)/257) 3 by decide +kernel).trans (normalized 3 ds)
    have p97 := root 97 (by norm_num) (by decide) (by decide) d
    have p7 := child 97 p97 7 (by norm_num) (by decide) (by decide) (by decide)
    exact disjoint_left.mp h.2.1 p7 (by decide)
  have not_five : ¬5∣s := by
    intro ds
    have d : 4278255361∣S := (show 4278255361∣(fun u : ℕ => (2^(8*u)+1)/257) 5 by decide +kernel).trans (normalized 5 ds)
    have seed := root _ EightPrimeCertificates.prime_4278255361 (by decide) (by decide) d
    have next := child _ seed _ EightPrimeCertificates.prime_2139127681 (by decide) (by decide) (by norm_num)
    have p101 := child _ next 101 (by norm_num) (by decide) (by decide) (by norm_num)
    have p17 := child _ p101 17 (by norm_num) (by decide) (by decide) (by decide)
    exact disjoint_left.mp h.2.1 p17 (by decide)
  intro p pp pd
  by_contra! small
  have cases : ∀i:Fin 7,i.val.Prime → i.val=2 ∨ i.val=3 ∨ i.val=5 := by decide +kernel
  rcases cases ⟨p,small⟩ pp with two|three|five
  · change p=2 at two
    subst p
    have even := even_iff_two_dvd.mpr pd
    exact (Nat.not_even_iff_odd.mpr odd) even
  · exact not_three (three ▸ pd)
  · exact not_five (five ▸ pd)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- In the exponent-eleven branch at exact binary level three, the odd multiplier
above one is prime or a square of a prime congruent to two modulo three. The
square case forces an additional Mersenne prime. -/
theorem unitary_multiplier_shape {n s : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeated : ∀p : ℕ,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (eleven : n.factorization 3=11)
    (form : padicValNat 2 n=8*s) (odd : Odd s) :
    s=1 ∨ s.Prime ∨ ∃p,p.Prime ∧ p%3=2 ∧ s=p^2 ∧ (2^(8*p+1)-1).Prime := by
  have residue : padicValNat 2 n%16=8 := by
    obtain ⟨k,hk⟩:=odd
    omega
  obtain ⟨S,R,h⟩:=saturated perfect repeated eleven residue
  exact multiplier_shape h form odd (multiplier_primes_large h form odd)

end ElevenEightBridge


end E11EightMod48

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R2

/-- The odd multiplier is prime and is one modulo three. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n p a : ℕ, a=padicValNat 2 n →
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    a % 16 = 8 →
    262 ≤ a →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 2, 3, 5, 7, 8, 9, 11, 13, 269, 271, 311, 313, 347, 353, 383} : Finset ℕ) →
      a % (2 * d) ≠ d) →
    a % 48 = 8 →
    (∀ d ∈ (({536, 712, 776, 824, 856, 1384, 1432, 1544, 1688, 1784, 1816, 1864, 1912, 2056, 2104, 2168, 2216, 2536, 2648, 2824, 3064, 3176, 3272, 3352, 3544} : Finset ℕ) ∪
      {3592, 3704, 3832, 3896, 4024, 4184, 4376, 4568, 4856, 4904, 5128, 5384, 5608, 5752, 6008, 6056, 6152, 6296, 6568, 6856, 7016, 7048, 7096, 7256, 7528} ∪
      {7768, 8104, 8728, 9208, 9544, 9704, 9784, 9832, 9896, 10264, 10312, 10424, 11416, 11768, 11864, 11992, 12088, 12424, 12472, 12536, 12568, 12664, 12968, 13016, 13256} ∪
      {13336, 13544, 13768, 13864, 13928, 14216, 14296, 14648, 14984, 15032, 15256, 15304, 15464, 15608, 15944, 16504, 16648, 16712, 16792, 17032, 17096, 17944, 18152, 18248, 18344} ∪
      {18376, 18472, 18488, 18712, 18968, 19144, 19192, 19288, 19336, 19384, 19672, 19736, 19816, 20248, 20312, 20392, 20408, 20728, 21464, 21496, 21592, 21752, 21832, 21928, 22216} ∪
      {22312, 22552, 23032, 23272, 23336, 23752, 23992, 24088, 24664, 24872, 24952, 25016, 25336, 25624, 25864, 26008, 26504, 26584, 26648, 26872, 27128, 27304, 27656, 27688, 27736} ∪
      {27752, 27928, 28328, 28648, 28664, 28856, 28936, 29416, 29528, 29576, 29768, 29816, 30232, 30344, 30424, 30568, 30664, 30776, 31048, 31544, 31912, 32216, 32744, 33496, 33848} ∪
      {33928, 34088, 34184, 34312, 34792, 35176, 35272, 35704, 36104, 36728, 36776, 36968, 37112, 37256, 37288, 37768, 37784, 38392, 38408, 38648, 39448, 39496, 39896, 39992}),
      a % (2 * d) ≠ d) →
    p.Prime → p%3=1 →
    a=8*p → a≤A

/-- The odd multiplier is a prime square. Its prime is two modulo three
and its companion Mersenne number must itself be prime. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n p a : ℕ, a=padicValNat 2 n →
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 →
    a % 16 = 8 →
    262 ≤ a →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1, 2, 3, 5, 7, 8, 9, 11, 13, 269, 271, 311, 313, 347, 353, 383} : Finset ℕ) →
      a % (2 * d) ≠ d) →
    a % 48 = 8 →
    (∀ d ∈ (({536, 712, 776, 824, 856, 1384, 1432, 1544, 1688, 1784, 1816, 1864, 1912, 2056, 2104, 2168, 2216, 2536, 2648, 2824, 3064, 3176, 3272, 3352, 3544} : Finset ℕ) ∪
      {3592, 3704, 3832, 3896, 4024, 4184, 4376, 4568, 4856, 4904, 5128, 5384, 5608, 5752, 6008, 6056, 6152, 6296, 6568, 6856, 7016, 7048, 7096, 7256, 7528} ∪
      {7768, 8104, 8728, 9208, 9544, 9704, 9784, 9832, 9896, 10264, 10312, 10424, 11416, 11768, 11864, 11992, 12088, 12424, 12472, 12536, 12568, 12664, 12968, 13016, 13256} ∪
      {13336, 13544, 13768, 13864, 13928, 14216, 14296, 14648, 14984, 15032, 15256, 15304, 15464, 15608, 15944, 16504, 16648, 16712, 16792, 17032, 17096, 17944, 18152, 18248, 18344} ∪
      {18376, 18472, 18488, 18712, 18968, 19144, 19192, 19288, 19336, 19384, 19672, 19736, 19816, 20248, 20312, 20392, 20408, 20728, 21464, 21496, 21592, 21752, 21832, 21928, 22216} ∪
      {22312, 22552, 23032, 23272, 23336, 23752, 23992, 24088, 24664, 24872, 24952, 25016, 25336, 25624, 25864, 26008, 26504, 26584, 26648, 26872, 27128, 27304, 27656, 27688, 27736} ∪
      {27752, 27928, 28328, 28648, 28664, 28856, 28936, 29416, 29528, 29576, 29768, 29816, 30232, 30344, 30424, 30568, 30664, 30776, 31048, 31544, 31912, 32216, 32744, 33496, 33848} ∪
      {33928, 34088, 34184, 34312, 34792, 35176, 35272, 35704, 36104, 36728, 36776, 36968, 37112, 37256, 37288, 37768, 37784, 38392, 38408, 38648, 39448, 39496, 39896, 39992}),
      a % (2 * d) ≠ d) →
    p.Prime → p%3=2 →
    (2^(8*p+1)-1).Prime → a=8*p^2 → a≤A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
  rintro ⟨A,primeCase⟩ ⟨B,squareCase⟩
  refine ⟨max A B,?_⟩
  intro n perfect repeated eleven level lower sieve residue extra
  let a:=padicValNat 2 n
  let s:=6*(a/48)+1
  have form : padicValNat 2 n=8*s := by dsimp [s,a]; omega
  have odd : Odd s := ⟨3*(a/48),by dsimp [s]; omega⟩
  have mod3 : s%3=1 := by dsimp [s]; omega
  rcases E11EightMod48.ElevenEightBridge.unitary_multiplier_shape perfect repeated eleven form odd with
    one | prime | ⟨p,pp,pm,square,mersenne⟩
  · omega
  · exact (primeCase n s _ rfl perfect repeated eleven level lower sieve residue extra prime mod3 form).trans (le_max_left _ _)
  · rw [square] at form
    exact (squareCase n p _ rfl perfect repeated eleven level lower sieve residue extra pp pm mersenne form).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R2
