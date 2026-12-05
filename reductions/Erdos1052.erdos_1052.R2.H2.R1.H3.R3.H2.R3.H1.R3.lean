import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R3
import Mathlib

/-! Reducing a binary seed exponent modulo the Mersenne exponent in both directions gives a quantitative restriction on a supplier chain. The chain existence and telescope lemmas are from the merged reduction of this step in PR 65483. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R3_H1_R3

open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R3 (unique_shifted_parent)

private theorem follow_pos {p : ℕ} (hp : 0 < p) {ms : List ℕ}
    (hm : ∀ m ∈ ms, 2 ≤ m) : 0 < (ms.foldr (fun m v : ℕ => m*v-1) p) := by
  induction ms with
  | nil => exact hp
  | cons m ms ih =>
    have h1 := hm m (.head _)
    have h2 := ih (fun n hn => hm n (.tail _ hn))
    have := Nat.mul_le_mul h1 (Nat.succ_le_of_lt h2)
    change 0 < m * (ms.foldr (fun m v : ℕ => m*v-1) p) - 1
    omega

private theorem telescope {p : ℕ} (hp : 0 < p) {ms : List ℕ}
    (hm : ∀ m ∈ ms, 2 ≤ m) :
    (ms.foldr (fun m v : ℕ => m*v-1) p) + (ms.foldr (fun m v : ℕ => m*v+1) 1) = ms.prod * (p + 1) := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    have ht := fun n (hn : n ∈ ms) => hm n (.tail _ hn)
    have h1 := hm m (.head _)
    have h2 := follow_pos hp ht
    have h3 := Nat.mul_pos (show 0 < m by omega) h2
    change m * (ms.foldr (fun m v : ℕ => m*v-1) p) - 1 + (m * (ms.foldr (fun m v : ℕ => m*v+1) 1) + 1) = (m * ms.prod) * (p+1)
    calc
      _ = m * ((ms.foldr (fun m v : ℕ => m*v-1) p) + (ms.foldr (fun m v : ℕ => m*v+1) 1)) := by rw [Nat.mul_add]; omega
      _ = _ := by rw [ih ht, Nat.mul_assoc]

private theorem loss_lt {ms : List ℕ} (hm : ∀ m ∈ ms, 2 ≤ m) : (ms.foldr (fun m v : ℕ => m*v+1) 1) < 2 * ms.prod := by
  induction ms with
  | nil => decide
  | cons m ms ih =>
    have h1 := hm m (.head _)
    have h2 := ih (fun n hn => hm n (.tail _ hn))
    have h := Nat.mul_le_mul_left m (Nat.succ_le_of_lt h2)
    change m * (ms.foldr (fun m v : ℕ => m*v+1) 1) + 1 < 2 * (m * ms.prod)
    nlinarith only [h1, h]

private theorem descend_to_seed_supported (P : ℕ → Prop) {p seed u : ℕ} {S : Finset ℕ}
    (hp : 2 ≤ p) (hpS : p ∈ S) (hS : ∀ x ∈ S, x ≤ u)
    (step : ∀ x ∈ S, p ≤ x → x ∣ seed ∨
      ∃ y ∈ S, ∃ m : ℕ, 2 ≤ m ∧ P m ∧ y = m * x - 1) :
    ∃ ms : List ℕ, (∀ m ∈ ms, 2 ≤ m ∧ P m) ∧ (∀ xs ∈ ms.tails, (xs.foldr (fun m v : ℕ => m*v-1) p) ∈ S) ∧ (ms.foldr (fun m v : ℕ => m*v-1) p) ∣ seed ∧
      (p+1).factorization 2 + (ms.map (fun m : ℕ => m.factorization 2)).sum ≤ ∑ x ∈ S, (x+1).factorization 2 := by
  let cost (x : ℕ) := (x+1).factorization 2
  have go (n : ℕ) : ∀ ms : List ℕ, ∀ T : Finset ℕ,
      (∀ m ∈ ms, 2 ≤ m ∧ P m) → (∀ xs ∈ ms.tails, (xs.foldr (fun m v : ℕ => m*v-1) p) ∈ S) → (ms.foldr (fun m v : ℕ => m*v-1) p) ∈ S → p ≤ (ms.foldr (fun m v : ℕ => m*v-1) p) →
      T ⊆ S → (∀ x ∈ T, x ≤ (ms.foldr (fun m v : ℕ => m*v-1) p)) →
      cost p + (ms.map (fun m : ℕ => m.factorization 2)).sum ≤ ∑ x ∈ T, cost x → u - (ms.foldr (fun m v : ℕ => m*v-1) p) ≤ n →
      ∃ mlist : List ℕ, (∀ m ∈ mlist, 2 ≤ m ∧ P m) ∧ (∀ xs ∈ mlist.tails, (xs.foldr (fun m v : ℕ => m*v-1) p) ∈ S) ∧ (mlist.foldr (fun m v : ℕ => m*v-1) p) ∣ seed ∧
        cost p + (mlist.map (fun m : ℕ => m.factorization 2)).sum ≤ ∑ x ∈ S, cost x := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro ms T hms hsupp hx hpx hT hmax hcost hn
      rcases step _ hx hpx with hseed | ⟨y,hy,m,hm,hmP,hyx⟩
      · exact ⟨ms,hms,hsupp,hseed,hcost.trans (Finset.sum_le_sum_of_subset hT)⟩
      · have hx2 : 2 ≤ (ms.foldr (fun m v : ℕ => m*v-1) p) := hp.trans hpx
        have hprod := Nat.mul_le_mul_right ((ms.foldr (fun m v : ℕ => m*v-1) p)) hm
        have hxy : (ms.foldr (fun m v : ℕ => m*v-1) p) < y := by omega
        have hy1 : y+1 = m * (ms.foldr (fun m v : ℕ => m*v-1) p) := by omega
        have hval : m.factorization 2 ≤ cost y := by
          change m.factorization 2 ≤ (y+1).factorization 2
          exact (Nat.factorization_le_iff_dvd (by omega : m ≠ 0) (by omega : y+1 ≠ 0)).2
            (hy1 ▸ dvd_mul_right m ((ms.foldr (fun m v : ℕ => m*v-1) p))) 2
        have hnew : ((m :: ms).foldr (fun m v : ℕ => m*v-1) p) = y := hyx.symm
        have hyT : y ∉ T := fun h => (not_lt_of_ge (hmax y h)) hxy
        have hyu := hS y hy
        refine ih (u-y) (by omega) (m::ms) (insert y T) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · simpa [hm, hmP] using hms
        · intro xs hxs
          rw [List.tails_cons, List.mem_cons] at hxs
          rcases hxs with rfl | ht
          · exact hnew ▸ hy
          · exact hsupp xs ht
        · simpa only [hnew] using hy
        · simpa only [hnew] using hpx.trans hxy.le
        · exact Finset.insert_subset hy hT
        · intro i hi
          rw [hnew]
          rcases Finset.mem_insert.mp hi with rfl | hi
          · exact le_rfl
          · exact (hmax i hi).trans hxy.le
        · rw [Finset.sum_insert hyT]
          change cost p + (m.factorization 2 + (ms.map (fun m : ℕ => m.factorization 2)).sum) ≤ cost y + ∑ x ∈ T, cost x
          omega
        · simp only [hnew, le_refl]
  exact go u [] {p} (by simp) (by simpa using hpS) hpS le_rfl (by simpa using hpS)
    (by simp) (by simp) (by omega)

private theorem balance_supplier_step {c a p : ℕ} {S : Finset ℕ}
    (ha : 0 < a) (hc : Odd c) (hcore : (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) < p)
    (hS : ∀ x ∈ S, x.Prime ∧ ¬ x ∣ 2^a*c)
    (hbal : (∏ q ∈ (2^a*c).primeFactors, (1 + q ^ (2^a*c).factorization q)) *
      (∏ q ∈ S, (1 + q)) = (2*(2^a*c))*(∏ q ∈ S, q)) :
    ∀ x ∈ S, p ≤ x → x ∣ 2^a+1 ∨ ∃ y ∈ S, ∃ m : ℕ, 2 ≤ m ∧ y = m*x-1 := by
  intro x hx hpx
  by_cases seed : x ∣ 2^a+1
  · exact Or.inl seed
  have hpos : 0 < ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) :=
    Finset.prod_pos fun _ _ => by omega
  have hnot : ¬ x ∣ ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) := by
    intro h
    exact (Nat.not_le_of_gt (hcore.trans_le hpx)) (Nat.le_of_dvd hpos h)
  obtain ⟨_, y, hy, hmin, hyx, _, _⟩ := unique_shifted_parent ha hc hx hS hbal seed hnot
  obtain ⟨m, hmul⟩ := hyx
  have x2 := (hS x hx).1.two_le
  refine Or.inr ⟨y, hy, m, ?_, ?_⟩
  · by_contra! h
    have := Nat.mul_le_mul_left x (show m ≤ 1 by omega)
    simp only [Nat.mul_one] at this
    omega
  · rw [Nat.mul_comm m x]
    omega

private theorem balance_even_supplier_step {c a p : ℕ} {S : Finset ℕ}
    (ha : 0 < a) (hc : Odd c) (hcore : (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) < p)
    (hS : ∀ x ∈ S, x.Prime ∧ ¬ x ∣ 2^a*c)
    (hbal : (∏ q ∈ (2^a*c).primeFactors, (1 + q ^ (2^a*c).factorization q)) *
      (∏ q ∈ S, (1 + q)) = (2*(2^a*c))*(∏ q ∈ S, q)) :
    ∀ x ∈ S, p ≤ x → x ∣ 2^a+1 ∨ ∃ y ∈ S, ∃ m : ℕ, 2 ≤ m ∧ Even m ∧ y = m*x-1 := by
  intro x hx hpx
  rcases balance_supplier_step ha hc hcore hS hbal x hx hpx with hs | ⟨y, hy, m, hm, hmy⟩
  · exact Or.inl hs
  have ht : 2 ∣ 2^a*c := dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c
  have hodd (z : ℕ) (hz : z ∈ S) : Odd z :=
    (hS z hz).1.odd_of_ne_two (fun h => (hS z hz).2 (h ▸ ht))
  have hpos := Nat.mul_pos (show 0 < m by omega) (hS x hx).1.pos
  have hprod : m*x = y+1 := by omega
  obtain ⟨u,hu⟩ := hodd y hy
  have h2 : 2 ∣ m*x := ⟨u+1,by omega⟩
  have hme : 2 ∣ m := (Nat.prime_two.dvd_mul.mp h2).resolve_right (hodd x hx).not_two_dvd_nat
  exact Or.inr ⟨y,hy,m,hm,even_iff_two_dvd.mpr hme,hmy⟩

private theorem product_le_offset (ms : List ℕ) :
    ms.prod ≤ ms.foldr (fun m v : ℕ => m*v+1) 1 := by
  induction ms with
  | nil => exact le_rfl
  | cons m ms ih =>
    change m*ms.prod ≤ m*(ms.foldr (fun m v : ℕ => m*v+1) 1)+1
    exact (Nat.mul_le_mul_left m ih).trans (Nat.le_succ _)

/-- Reduce the exponent to the nearest multiple of the Mersenne exponent,
using both possible directions before taking the smaller remainder. -/
private theorem nearest_bound {M C x k a : ℕ} (hk : 3≤k) (mp : 0 < M) (mc : M≤C)
    (shape : x+C=M*2^k) (div : x∣2^a+1) :
    (x ∣ 2^(a%k)*C^(a/k)+M^(a/k)) ∧
    (x ∣ C^(a/k+1)+2^(k-a%k)*M^(a/k+1)) ∧
    x ≤ (2^(k/2)+1)*C^(a/k+1) := by
  let u := a/k
  let j := a%k
  have remLt : j < k := Nat.mod_lt _ (by omega)
  have decomp : k*u+j=a := by
    dsimp [u,j]
    exact (Nat.add_comm _ _).trans (Nat.mod_add_div a k)
  have offset : k*(u+1)=a+(k-j) := by rw [Nat.mul_succ]; omega
  have seed := (ZMod.natCast_eq_zero_iff _ _).mpr div
  push_cast at seed
  have trans := congrArg (Nat.cast : ℕ → ZMod x) shape
  push_cast at trans
  have shift : (M:ZMod x)*2^k=C := by simpa only [ZMod.natCast_self,zero_add] using trans.symm
  have pw (v : ℕ) : (M:ZMod x)^v*2^(k*v)=(C:ZMod x)^v := by rw [pow_mul,←mul_pow,shift]
  have one : x ∣ 2^j*C^u+M^u := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    calc
      _ = (M:ZMod x)^u*((2:ZMod x)^(k*u+j)+1) := by rw [←pw u,pow_add]; ring
      _ = 0 := by rw [decomp,seed,mul_zero]
  have two : x ∣ C^(u+1)+2^(k-j)*M^(u+1) := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    calc
      _ = (M:ZMod x)^(u+1)*2^(k-j)*((2:ZMod x)^a+1) := by
        rw [←pw (u+1),offset,pow_add]; ring
      _ = 0 := by rw [seed,mul_zero]
  have cp : 0 < C := mp.trans_le mc
  have Cm : C^u≤C^(u+1) := Nat.pow_le_pow_right cp (Nat.le_succ u)
  have Mm : M^u≤C^(u+1) := (Nat.pow_le_pow_left mc _).trans Cm
  refine ⟨one,two,?_⟩
  by_cases near : j≤k/2
  · have h := Nat.le_of_dvd (by positivity : 0 < 2^j*C^u+M^u) one
    have top := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) near) Cm
    exact h.trans (by nlinarith only [top,Mm])
  · have down : k-j≤k/2 := by omega
    have h := Nat.le_of_dvd (by positivity : 0 < C^(u+1)+2^(k-j)*M^(u+1)) two
    have top := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) down)
      (Nat.pow_le_pow_left mc (u+1))
    exact h.trans (by nlinarith only [top])

private theorem moderate_growth {M C x k a s : ℕ} (hk : 3≤k) (mp : 0 < M) (mc : M≤C)
    (cmax : C < 2*M) (shape : x+C=M*2^k) (bound : x≤(2^(k/2)+1)*C^(a/k+1))
    (moderate : M≤2^s) : k*(k-4) ≤ 2*(s+1)*a := by
  let u := a/k
  let j := k/2
  have cp : 0<C := mp.trans_le mc
  have jpos : 1≤j := by dsimp [j]; omega
  have base2 : 2≤(2:ℕ)^j := by simpa using (Nat.pow_le_pow_right (by decide : 0<2) jpos)
  have carry : C≤C^(u+1) := by simpa using (Nat.pow_le_pow_right cp (Nat.succ_le_succ (Nat.zero_le u)))
  have whole : M*2^k ≤ 2^(j+1)*C^(u+1) := by
    have add := Nat.add_le_add bound carry
    have scale := Nat.mul_le_mul_right (C^(u+1)) (show 2^j+2≤2^(j+1) by rw [pow_succ]; omega)
    change x+C≤(2^j+1)*C^(u+1)+C^(u+1) at add
    rw [←shape]
    exact add.trans (by nlinarith only [scale])
  have cmul : 2*M ≤ 2^(s+1) := by rw [pow_succ]; omega
  have cup : C^u≤(2^(s+1))^u := Nat.pow_le_pow_left (cmax.le.trans cmul) u
  have raise := Nat.mul_le_mul cup cmax.le
  have mul := Nat.mul_le_mul_left (2^(j+1)) raise
  rw [pow_succ C] at whole
  have comparison : M*2^k ≤ M*2^(j+2+(s+1)*u) := calc
    _ ≤ 2^(j+1)*((2^(s+1))^u*(2*M)) := whole.trans mul
    _ = _ := by rw [pow_add (2:ℕ) (j+2),pow_mul,show j+2=(j+1)+1 by omega,pow_succ (2:ℕ) (j+1)]; ring
  have powers : 2^k≤(2:ℕ)^(j+2+(s+1)*u) := by
    by_contra! bad
    exact (not_lt_of_ge comparison) (Nat.mul_lt_mul_of_pos_left bad mp)
  have indices : k≤j+2+(s+1)*u := by
    by_contra! bad
    exact (not_lt_of_ge powers) (pow_lt_pow_right₀ (by decide) bad)
  have small : k-4≤2*((s+1)*u) := by dsimp [j] at indices; omega
  have d := Nat.mul_le_mul_left k small
  have ku : k*u≤a := by
    have rem := Nat.mod_add_div a k
    dsimp [u]
    omega
  have e := Nat.mul_le_mul_left (2*(s+1)) ku
  nlinarith only [d,e]

/-- Moderate multiplier products force a lower bound on the binary exponent. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card →
    ∃ V : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      ∀ p ∈ S, ∀ (k : ℕ) (ms : List ℕ),
        (∏ q ∈ c.primeFactors, (1+q^c.factorization q)) < p →
        3≤k → Odd k → 2^k=1+p → (∀ m∈ms, 2 ≤ m ∧ Even m) →
        (∀ xs∈ms.tails, xs.foldr (fun m v : ℕ => m*v-1) p ∈ S) →
        let M := ms.prod
        let C := ms.foldr (fun m v : ℕ => m*v+1) 1
        let x := ms.foldr (fun m v : ℕ => m*v-1) p
        x∣2^a+1 → x∣2^(a%k)*C^(a/k)+M^(a/k) →
        x∣C^(a/k+1)+2^(k-a%k)*M^(a/k+1) →
        M≤2^(Nat.sqrt k) → (∀ s : ℕ, M≤2^s → k*(k-4)≤2*(s+1)*a) → k≤V

/-- Large multiplier products force a prime endpoint substantially larger than the start. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card →
    ∃ V : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      ∀ p ∈ S, ∀ (k : ℕ) (ms : List ℕ),
        (∏ q ∈ c.primeFactors, (1+q^c.factorization q)) < p →
        3≤k → Odd k → 2^k=1+p → (∀ m∈ms, 2 ≤ m ∧ Even m) →
        (∀ xs∈ms.tails, xs.foldr (fun m v : ℕ => m*v-1) p ∈ S) →
        let M := ms.prod
        let C := ms.foldr (fun m v : ℕ => m*v+1) 1
        let x := ms.foldr (fun m v : ℕ => m*v-1) p
        x∣2^a+1 → x∣2^(a%k)*C^(a/k)+M^(a/k) →
        x∣C^(a/k+1)+2^(k-a%k)*M^(a/k+1) →
        2^(Nat.sqrt k)<M → 2^(Nat.sqrt k)*(2^k-2)<x → k≤V

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R3.H1 := by
  intro one many c hc powerful count
  obtain ⟨A,ha⟩ := one c hc powerful count
  obtain ⟨B,hb⟩ := many c hc powerful count
  let D := ∏ q ∈ c.primeFactors, (1+q^c.factorization q)
  refine ⟨max D (max A B),?_⟩
  intro a S b u age size sub pr bal p hp hk odd _ start _ _ _
  let k := (1+p).factorization 2
  by_cases sm : p≤D
  · have less : k<2^k := Nat.lt_two_pow_self
    change 2^k=1+p at start
    exact (show k≤D by omega).trans (le_max_left _ _)
  have head : D<p := by omega
  have upper (q : ℕ) (hq : q∈S) : q≤u := (Finset.mem_Icc.mp (sub hq)).2
  have step := balance_even_supplier_step (by omega : 0<a) hc head pr bal
  obtain ⟨ms,hm,supp,seed,_⟩ := descend_to_seed_supported Even (pr p hp).1.two_le hp upper step
  let M := ms.prod
  let C := ms.foldr (fun m v : ℕ => m*v+1) 1
  let x := ms.foldr (fun m v : ℕ => m*v-1) p
  have ml : ∀ m∈ms, 2 ≤ m := fun m h => (hm m h).1
  have cmax : C<2*M := loss_lt ml
  have mp : 0 < M := by omega
  have mc : M≤C := product_le_offset ms
  have shape : x+C=M*2^k := by
    change 2^k=1+p at start
    rw [start,Nat.add_comm 1 p]
    exact telescope (pr p hp).1.pos ml
  obtain ⟨first,second,cap⟩ := nearest_bound hk mp mc shape seed
  by_cases medium : M≤2^(Nat.sqrt k)
  · exact (ha a S age size sub pr bal p hp k ms head hk odd start hm supp seed first second medium
      (fun s hs => moderate_growth hk mp mc cmax shape cap hs)).trans
      ((le_max_left A B).trans (le_max_right _ _))
  · have gt : 2^(Nat.sqrt k)<M := by omega
    have le := Nat.mul_le_mul_right (2^k-2) gt.le
    have one : 2≤(2:ℕ)^k := by simpa using Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 1≤k by omega)
    have eq : M*(2^k-2)+2*M=M*2^k := by
      have d : 2^k-2+2=(2:ℕ)^k := by omega
      have prod := congrArg (M*·) d
      simpa only [Nat.mul_add,Nat.mul_comm M 2] using prod
    have big : 2^(Nat.sqrt k)*(2^k-2)<x := by omega
    exact (hb a S age size sub pr bal p hp k ms head hk odd start hm supp seed first second gt big).trans
      ((le_max_right A B).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R3_H1_R3
