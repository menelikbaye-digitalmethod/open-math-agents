import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3
import Mathlib

/-!
Bounded repeated support and terminal width force any unbounded family to
contain the prefixes of a single infinite increasing prime chain. An ultrafilter
stabilizes every bounded interval of primes. The limit has finitely many
terminals and unique successors, so tracing predecessors produces a ray.
A periodic word of bounded edge multipliers is impossible: reduce the ray
modulo a sufficiently late prime and cancel backwards across whole periods.
The two remaining obstructions concern bounded aperiodic multipliers and
unbounded multipliers, respectively.
-/
-- uses note #222829
-- uses note #222831
-- uses note #222834
-- uses note #222835
-- uses note #222836
-- uses note #222840
-- uses note #222841
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R3
open Finset Filter

def H1 : Prop :=
  ∀ (q B W : ℕ) (f m : ℕ → ℕ) (M : ℕ) , StrictMono f → (∀ j, (f j).Prime) →
    (∀ j, f (j+1)+1=m j*f j) →
    (∀ j, m j ≤ M) → (∀ N d : ℕ, 0 < d → ∃ j ≥ N, m (j+d) ≠ m j) →
    ∃ k A : ℕ, ∀ n : ℕ,
      let S := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z≠1)
      let P := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z=1)
      Erdos1052.IsUnitaryPerfect n → 3 ∈ S → q ∈ S → q ≠ 3 →
      (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ),
      n.factorization 3 % (2 * d) = d) → S.card ≤ B →
      (P.filter (fun z => ∀ c ∈ P, ¬c ∣ z+1)).card ≤ W →
      A < n.factorization 2 → ∃ j ≤ k, f j ∉ P

def H2 : Prop :=
  ∀ (q B W : ℕ) (f m : ℕ → ℕ) , StrictMono f → (∀ j, (f j).Prime) →
    (∀ j, f (j+1)+1=m j*f j) →
    (∀ M : ℕ, ∃ j, M < m j) →
    ∃ k A : ℕ, ∀ n : ℕ,
      let S := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z≠1)
      let P := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z=1)
      Erdos1052.IsUnitaryPerfect n → 3 ∈ S → q ∈ S → q ≠ 3 →
      (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ),
      n.factorization 3 % (2 * d) = d) → S.card ≤ B →
      (P.filter (fun z => ∀ c ∈ P, ¬c ∣ z+1)).card ≤ W →
      A < n.factorization 2 → ∃ j ≤ k, f j ∉ P

set_option maxHeartbeats 4000000 in
theorem concentrate (B K : ℕ) : ∃ Y A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z≠1)).card ≤ B → A < n.factorization 2 →
    K < ((n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z=1)).filter (fun p => p ≤ Y)).card := by
  classical
  let weight (S : Finset ℕ) (n : ℕ) : ℚ :=
    ∏ p ∈ S, (3/4 : ℚ)^(n.factorization p)

  have expand {S : Finset ℕ} {n : ℕ} (hn : n≠0) (hs : n.primeFactors ⊆ S) :
      n = ∏ p ∈ S,p^n.factorization p := by
    calc
      n = ∏ p∈n.primeFactors, p^n.factorization p := Nat.prod_primeFactors_pow_factorization hn
      _ = _ := by
        apply Finset.prod_subset hs
        intro p _ hp
        have he : n.factorization p = 0 := by
          by_contra h
          exact hp ((Nat.support_factorization n) ▸ (Finsupp.mem_support_iff.mpr h))
        simp [he]

  have envelope {S : Finset ℕ} {n : ℕ} (hn : n≠0) (hs : n.primeFactors ⊆ S)
      (hbase : ∀ p∈S, 2≤p) : 1 ≤ (n:ℚ)*(weight S n)^2 := by
    have ex := congrArg (fun t : ℕ => (t:ℚ)) (expand hn hs)
    push_cast at ex
    unfold weight
    rw [ex,← Finset.prod_pow,← Finset.prod_mul_distrib]
    apply Finset.one_le_prod
    intro p hp
    rw [← pow_mul, Nat.mul_comm (n.factorization p) 2,pow_mul, ← mul_pow]
    have low : (2:ℚ) ≤ p := by exact_mod_cast hbase p hp
    exact one_le_pow₀ (by norm_num; linarith)

  have total {S X : Finset ℕ} (hs : ∀ n∈X, n≠0 ∧ n.primeFactors ⊆ S) :
      ∑ n∈X, weight S n ≤ (4:ℚ)^S.card := by
    classical
    let m := X.sup (fun n => S.sup (fun p => n.factorization p))
    let f := fun (n : ℕ) (p : S) => n.factorization p.val
    let w := fun (g : S → ℕ) => ∏ p : S,(3/4:ℚ)^(g p)
    have val (n : ℕ) : w (f n) = weight S n := by
      exact Finset.prod_coe_sort S (fun p => (3/4:ℚ)^n.factorization p)
    have inj : Set.InjOn f X := by
      intro x hx y hy heq
      have eqs (p : ℕ) (hp : p∈S) : x.factorization p=y.factorization p := congrFun heq ⟨p,hp⟩
      rw [expand (hs _ hx).1 (hs _ hx).2,expand (hs _ hy).1 (hs _ hy).2]
      exact prod_congr rfl (fun p hp => by rw [eqs p hp])
    let box := Fintype.piFinset (fun _ : S => range (m+1))
    have sub : X.image f ⊆ box := by
      intro g hg
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hg
      apply Fintype.mem_piFinset.mpr
      intro p
      have h := (Finset.le_sup (f:=fun z => n.factorization z) p.property).trans
        (Finset.le_sup (f:=fun z => S.sup (fun r => z.factorization r)) hn)
      exact mem_range.mpr (Nat.lt_succ_of_le h)
    have geom : ∀ k : ℕ, ∑ i∈range k, (3/4:ℚ)^i ≤ 4 := by
      intro k
      have he := geom_sum_mul (3/4:ℚ) k
      have hp : 0 ≤ (3/4:ℚ)^k := by positivity
      linarith
    calc
      ∑ n∈X, weight S n = ∑ g∈X.image f,w g := by rw [sum_image inj]; exact sum_congr rfl (fun n _ => (val n).symm)
      _ ≤ ∑ g∈box,w g := sum_le_sum_of_subset_of_nonneg sub (fun g _ _ => prod_nonneg (fun _ _ => by positivity))
      _ = ∏ _p : S, ∑ i∈range (m+1),(3/4:ℚ)^i := (Finset.prod_univ_sum _ _).symm
      _ ≤ ∏ _p : S,(4:ℚ) := prod_le_prod (fun _ _ => sum_nonneg (fun _ _ => by positivity)) (fun _ _ => geom _)
      _ = _ := by simp

  have charge {P T : Finset ℕ} (hT : T ⊆ P) (g : ℕ → ℕ)
      (hg : ∀ p∈P\T, g p ∈ P) (hi : Set.InjOn g (↑(P\T) : Set ℕ))
      (a F : ℕ → ℚ) (hpos : ∀ x∈P, a x ≤ F x)
      (edge : ∀ p∈P\T, F p ≤ F (g p)-a (g p)) :
      ∑ p∈P, a p ≤ ∑ t∈T, F t := by
    classical
    have sub : (P\T).image g ⊆ P := by
      intro x hx
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
      exact hg p hp
    have h : ∑ p∈P\T, F p ≤ ∑ p∈P, (F p-a p) := calc
      _ ≤ ∑ p∈P\T, (F (g p)-a (g p)) := sum_le_sum edge
      _ = ∑ x∈(P\T).image g,(F x-a x) := by rw [sum_image hi]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun x hx _ => sub_nonneg.mpr (hpos x hx))
    rw [sum_sub_distrib] at h
    have he := Finset.sum_sdiff hT (f:=F)
    linarith

  let toll (k p : ℕ) : ℚ := if k ≤ p-1 then 1/(p:ℚ) else 0

  let potential (k p : ℕ) : ℚ := 2/(max k (p-1) : ℕ)

  have toll_le {k p : ℕ} (hk : 1≤k) (hp : 3≤p) : toll k p ≤ potential k p := by
    unfold toll potential
    split_ifs with h
    · rw [max_eq_right h]
      have h1 : (0:ℚ) < (↑(p-1):ℚ) := by exact_mod_cast (show 0 < p-1 by omega)
      have le : (↑(p-1):ℚ) ≤ p := by exact_mod_cast Nat.sub_le p 1
      have := one_div_le_one_div_of_le h1 le
      exact this.trans (div_le_div_of_nonneg_right (by norm_num) h1.le)
    · positivity

  have edge_cost {k c p : ℕ} (hk : 1≤k) (hc : 3≤c) (hd : 2*c≤p+1) :
      potential k p ≤ potential k c - toll k c := by
    unfold toll potential
    have hcp : c-1 ≤ p-1 := by omega
    have h1 : (0:ℚ) < (↑(c-1):ℚ) := by exact_mod_cast (show 0<c-1 by omega)
    split_ifs with h
    · rw [max_eq_right h, max_eq_right (h.trans hcp)]
      have low : (2:ℚ)*(↑(c-1):ℚ) ≤ (↑(p-1):ℚ) := by exact_mod_cast (show 2*(c-1)≤p-1 by omega)
      have pos2 : (0:ℚ)< (↑(p-1):ℚ) := by linarith
      have le : 2/(↑(p-1):ℚ) ≤ 1/(↑(c-1):ℚ) := (div_le_div_iff₀ pos2 h1).mpr (by linarith)
      have hz : (↑(c-1):ℚ) ≤ c := by exact_mod_cast Nat.sub_le c 1
      have := one_div_le_one_div_of_le h1 hz
      have two : 2/(↑(c-1):ℚ) = 1/(↑(c-1):ℚ) + 1/(↑(c-1):ℚ) := by ring
      linarith only [le,this,two]
    · rw [sub_zero]
      have hle : (↑(max k (c-1)):ℚ) ≤ ↑(max k (p-1)) := by exact_mod_cast max_le_max_left k hcp
      exact div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast (show 0 < max k (c-1) by omega)) hle

  have terminal_cost {S : Finset ℕ} {p y : ℕ} (hp : 3≤p) (hy : 0<y)
      (hs : (p+1).primeFactors ⊆ S) (hb : ∀ r∈S, 2≤r) :
      potential (y^2) p ≤ 4*weight S (p+1)/(y:ℚ) := by
    let d := max (y^2) (p-1)
    let w := weight S (p+1)
    have hw : 0 ≤ w := prod_nonneg (fun _ _ => by positivity)
    have e := envelope (show p+1≠0 by omega) hs hb
    change 1≤ (↑(p+1):ℚ)*w^2 at e
    have h1 : (y:ℚ)^2 ≤ d := by exact_mod_cast (le_max_left (y^2) (p-1))
    have h2 : (↑(p+1):ℚ) ≤ 2*(d:ℚ) := by exact_mod_cast (show p+1≤2*d by dsimp [d]; omega)
    have h3 : 1 ≤ 2*(d:ℚ)*w^2 := e.trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))
    have hdNat : 0 < d := (pow_pos hy 2).trans_le (le_max_left _ _)
    have hd : (0:ℚ)<d := by exact_mod_cast hdNat
    have ys : (y:ℚ)^2 ≤ (2*((d:ℚ)*w))^2 := h1.trans (by nlinarith [mul_le_mul_of_nonneg_left h3 hd.le, sq_nonneg ((d:ℚ)*w)])
    have hy' : (y:ℚ) ≤ 2*((d:ℚ)*w) := (sq_le_sq₀ (by positivity) (by positivity)).mp ys
    change 2/(d:ℚ) ≤ 4*w/(y:ℚ)
    apply (div_le_div_iff₀ hd (by exact_mod_cast hy)).mpr
    linarith

  have forest_tail {P S : Finset ℕ} (hP : ∀ p∈P, 3≤p)
      (unique : ∀ c∈P, ∀ p∈P, ∀ q∈P, c∣p+1 → c∣q+1 → p=q)
      (grow : ∀ c∈P, ∀ p∈P, c∣p+1 → 2*c≤p+1)
      (term : ∀ p∈P, (∀ c∈P, ¬c∣p+1) → (p+1).primeFactors ⊆ S)
      (hb : ∀ r∈S, 2≤r) (y : ℕ) (hy : 0<y) :
      ∑ p∈P.filter (fun p => y^2≤p-1), 1/(p:ℚ) ≤ 4*(4:ℚ)^S.card/(y:ℚ) := by
    classical
    let T := P.filter (fun p => ∀ c∈P, ¬c∣p+1)
    have choice (p : ℕ) (hp : p∈P\T) : ∃ c∈P, c∣p+1 := by
      obtain ⟨hp,ht⟩ := mem_sdiff.mp hp
      by_contra! h
      exact ht (mem_filter.mpr ⟨hp,h⟩)
    choose! g hg hd using choice
    have inj : Set.InjOn g (↑(P\T) : Set ℕ) := by
      intro x hx z hz eq
      exact unique _ (hg x hx) x (mem_sdiff.mp hx).1 z (mem_sdiff.mp hz).1 (hd x hx) (eq ▸ hd z hz)
    have hk : 1 ≤ y^2 := pow_pos hy 2
    have ht := charge (filter_subset _ _) g hg inj (toll (y^2)) (potential (y^2))
      (fun p hp => toll_le hk (hP p hp)) (fun p hp => edge_cost hk
        (hP _ (hg _ hp)) (grow _ (hg _ hp) p (mem_sdiff.mp hp).1 (hd p hp)))
    rw [sum_filter]
    change ∑ p∈P, toll (y^2) p ≤ _
    calc _ ≤ ∑ t∈T, potential (y^2) t := ht
         _ ≤ ∑ t∈T, 4*weight S (t+1)/(y:ℚ) := sum_le_sum (fun t hh => terminal_cost
           (hP _ (mem_filter.mp hh).1) hy (term t (mem_filter.mp hh).1 (mem_filter.mp hh).2) hb)
         _ = 4*(∑ t∈T, weight S (t+1))/(y:ℚ) := by rw [mul_sum, sum_div]
         _ ≤ 4*(4:ℚ)^S.card/(y:ℚ) := by
           apply div_le_div_of_nonneg_right _ (by positivity)
           apply mul_le_mul_of_nonneg_left _ (by norm_num)
           let X := T.image (fun t => t+1)
           have use := total (S:=S) (X:=X) (by
             intro n hn
             obtain ⟨t,ht,rfl⟩ := mem_image.mp hn
             exact ⟨by omega,term t (mem_filter.mp ht).1 (mem_filter.mp ht).2⟩)
           have hi : Set.InjOn (fun t : ℕ => t+1) T := fun _ _ _ _ e => Nat.add_right_cancel e
           change (∑ n∈T.image (fun t : ℕ => t+1), weight S n) ≤ _ at use
           rw [sum_image hi] at use
           exact use


  let simple (n : ℕ) := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)

  let core (n : ℕ) := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p≠1)

  have simple_tail {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (y : ℕ) (hy : 0<y) :
      ∑ p∈(simple n).filter (fun p => y^2≤p-1), 1/(p:ℚ) ≤ 4*(4:ℚ)^((core n).card+1)/(y:ℚ) := by
    classical
    let P := simple n
    let S := insert 2 (core n)
    have fac := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul hn
    have prop (p : ℕ) (hp : p∈P) : p∈n.primeFactors ∧ p.Prime ∧ p≠2 ∧ n.factorization p=1 := by
      obtain ⟨h,h2,hs⟩ := mem_filter.mp hp
      exact ⟨h,Nat.prime_of_mem_primeFactors h,h2,hs⟩
    have shift (p : ℕ) (hp : p∈P) : p+1∣2*n := by
      have hp' := prop p hp
      have h := dvd_prod_of_mem (fun r => 1+r^n.factorization r) hp'.1
      rw [fac,hp'.2.2.2,pow_one,add_comm 1] at h
      exact h
    have unique : ∀ c∈P, ∀ p∈P, ∀ q∈P, c∣p+1 → c∣q+1 → p=q := by
      intro c hc p hp q hq hcp hcq
      have cc := prop c hc
      have pp := prop p hp
      have qq := prop q hq
      by_contra ne
      have sub : ({p,q}:Finset ℕ) ⊆ n.primeFactors := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact pp.1
        · rw [mem_singleton.mp hx]; exact qq.1
      have pair := Finset.prod_dvd_prod_of_subset _ _ (fun r => 1+r^n.factorization r) sub
      rw [fac,prod_pair ne,pp.2.2.2,qq.2.2.2,pow_one,pow_one,add_comm 1 p,add_comm 1 q] at pair
      have sq : c^2∣2*n := (by simpa [pow_two] using (mul_dvd_mul hcp hcq) : c^2∣(p+1)*(q+1)).trans pair
      have cop := (Nat.coprime_primes cc.2.1 Nat.prime_two).mpr cc.2.2.1
      have he := (cc.2.1.pow_dvd_iff_le_factorization hn.2.ne').mp ((cop.pow_left 2).dvd_of_dvd_mul_left sq)
      omega
    have term (p : ℕ) (hp : p∈P) (ht : ∀ c∈P, ¬c∣p+1) : (p+1).primeFactors ⊆ S := by
      intro r hr
      by_cases h2 : r=2
      · exact mem_insert.mpr (Or.inl h2)
      have rp := Nat.prime_of_mem_primeFactors hr
      have hd := Nat.dvd_of_mem_primeFactors hr
      have rn := (rp.dvd_mul.mp (hd.trans (shift p hp))).resolve_left (fun h =>
        h2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp h))
      have hmem := Nat.mem_primeFactors.mpr ⟨rp,rn,hn.2.ne'⟩
      exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨hmem,h2,fun hs => ht r (mem_filter.mpr ⟨hmem,h2,hs⟩) hd⟩))
    have hcard : S.card=(core n).card+1 := card_insert_of_notMem (by simp [core])
    have h := forest_tail (P:=P) (S:=S) (fun p hp => by
      have e := prop p hp
      have low := e.2.1.two_le
      omega) unique (fun c hc p hp hd =>
        OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le (prop c hc).2.1 (prop c hc).2.2.1
          (prop p hp).2.1 (prop p hp).2.2.1 hd) term (fun r hr => by
        rcases mem_insert.mp hr with rfl | hr
        · decide
        · exact (Nat.prime_of_mem_primeFactors (mem_filter.mp hr).1).two_le) y hy
    simpa only [hcard] using h

  have product_bound {P : Finset ℕ} (f : ℕ → ℚ) (hf : ∀ x∈P, 0≤f x)
      (h : ∑ x∈P, f x < 1) : ∏ x∈P,(1+f x) ≤ 1/(1-∑ x∈P,f x) := by
    classical
    induction P using Finset.induction_on with
    | empty => simp
    | @insert a P ha ih =>
      rw [sum_insert ha] at h ⊢
      rw [prod_insert ha]
      have hA := hf a (mem_insert_self a P)
      have hfP (x : ℕ) (hx : x∈P) := hf x (mem_insert_of_mem hx)
      have hP : (∑ x∈P, f x)<1 := by linarith
      have s0 := sum_nonneg hfP
      have d0 : 0 < 1-∑ x∈P,f x := by linarith
      have d1 : 0 < 1-(f a+∑ x∈P,f x) := by linarith
      have hh := mul_le_mul_of_nonneg_left (ih hfP hP) (by linarith : 0≤1+f a)
      refine hh.trans ?_
      rw [mul_one_div,div_le_div_iff₀ d0 d1]
      nlinarith [mul_nonneg hA s0,sq_nonneg (f a)]

  have small_product {P : Finset ℕ} (f : ℕ → ℚ) (hf : ∀ p∈P, 0≤f p) (t : ℕ)
      (h : ∑ p∈P, f p ≤ 1/((t:ℚ)+2)) :
      ∏ p∈P,(1+f p) ≤ 1+1/((t:ℚ)+1) := by
    let s := ∑ p∈P,f p
    change s ≤ _ at h
    have h0 : (0:ℚ)<(t:ℚ)+2 := by positivity
    have h1 : (0:ℚ)<(t:ℚ)+1 := by positivity
    have small : s<1 := h.trans_lt ((div_lt_one h0).mpr (by linarith))
    have p := product_bound f hf small
    refine p.trans ?_
    change 1/(1-s) ≤ _
    have low : 0 < 1-1/((t:ℚ)+2) := by rw [sub_pos]; exact (div_lt_one h0).mpr (by linarith)
    calc 1/(1-s) ≤ 1/(1-1/((t:ℚ)+2)) :=
           one_div_le_one_div_of_le low (by linarith)
         _ = _ := by
           have eq : 1-1/((t:ℚ)+2)=((t:ℚ)+1)/((t:ℚ)+2) := by field_simp; ring
           rw [eq,div_div_eq_mul_div]
           field_simp
           ring

  have tail_product (B t : ℕ) : ∃ Y : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      (core n).card ≤ B →
      ∏ p∈(simple n).filter (fun p => Y<p), (1+1/(p:ℚ)) ≤ 1+1/((t:ℚ)+1) := by
    let m := 4*4^(B+1)
    let y := m*(t+2)
    have hm : 0 < m := by dsimp [m]; positivity
    have hy : 0<y := Nat.mul_pos hm (by omega)
    refine ⟨y^2,?_⟩
    intro n hn hb
    apply small_product (fun p => 1/(p:ℚ)) (fun p _ => by positivity) t
    have h := simple_tail hn y hy
    have eq : (simple n).filter (fun p => y^2<p)=(simple n).filter (fun p => y^2 ≤ p-1) := by
      ext p
      simp only [mem_filter]
      constructor <;> rintro ⟨hp,hp'⟩ <;> exact ⟨hp,by have : 0<y^2 := pow_pos hy 2; omega⟩
    rw [eq]
    refine h.trans ?_
    have hM : 4*(4:ℚ)^((core n).card+1) ≤ m := by
      exact_mod_cast Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide : 0<4) (Nat.succ_le_succ hb))
    calc _ ≤ (m:ℚ)/y := div_le_div_of_nonneg_right hM (by positivity)
         _ = 1/((t:ℚ)+2) := by
           have mp : (0:ℚ) < m := by exact_mod_cast hm
           change (m:ℚ)/((↑(m*(t+2)):ℚ))=_
           push_cast
           field_simp

  have tuple_gap (k : ℕ) : ∃ D : ℕ, ∀ (x : Fin k → ℕ),
      let w := ∏ i, (1 + 1 / ((x i : ℚ) + 1))
      w < 2 → w * (1 + 1 / ((D : ℚ) + 1)) ≤ 2 := by
    classical
    let v (x : Fin k → ℕ) : ℚ := ∏ i, (1 + 1 / ((x i : ℚ) + 1))
    let g (x : Fin k → ℕ) : ℚᵒᵈ := OrderDual.toDual (v x)
    have mono : Monotone g := by
      intro x y hxy
      change v y ≤ v x
      apply Finset.prod_le_prod (fun i _ => by positivity)
      intro i _
      have h : (x i : ℚ) ≤ (y i : ℚ) := by exact_mod_cast hxy i
      have h0 : (0:ℚ) < (x i : ℚ)+1 := by positivity
      linarith [one_div_le_one_div_of_le h0 (by linarith : (x i : ℚ)+1 ≤ (y i : ℚ)+1)]
    let S := {x : Fin k → ℕ | v x < 2}
    have wf := ((Set.isPWO_of_wellQuasiOrderedLE S).image_of_monotone mono).isWF
    by_cases hne : (g '' S).Nonempty
    · let z := wf.min hne
      obtain ⟨x₀, hx₀, hz⟩ := wf.min_mem hne
      have hlt : v x₀ < 2 := hx₀
      obtain ⟨D, hD⟩ := exists_nat_gt (v x₀ / (2 - v x₀))
      refine ⟨D, ?_⟩
      intro x
      dsimp only
      intro hx
      have hmin := wf.min_le hne (show g x ∈ g '' S from ⟨x, hx, rfl⟩)
      rw [← hz] at hmin
      change v x ≤ v x₀ at hmin
      have hD0 : (0:ℚ) < (D:ℚ)+1 := by positivity
      have hD' := (div_lt_iff₀ (sub_pos.mpr hlt)).mp hD
      have hd : v x₀ / ((D:ℚ)+1) ≤ 2 - v x₀ :=
        (div_le_iff₀ hD0).mpr (by nlinarith)
      change v x * (1 + 1 / ((D:ℚ)+1)) ≤ 2
      refine (mul_le_mul_of_nonneg_right hmin (by positivity)).trans ?_
      rw [mul_add, mul_one, mul_one_div]
      linarith
    · refine ⟨0, ?_⟩
      intro x
      dsimp only
      intro hx
      exact False.elim (hne ⟨g x, x, hx, rfl⟩)

  have bounded_count (K : ℕ) : ∃ D : ℕ, ∀ (P : Finset ℕ) (f : ℕ → ℕ),
      P.card ≤ K → (∀ p ∈ P, 0 < f p) →
      let v := ∏ p ∈ P, (1 + 1 / (f p : ℚ))
      v < 2 → v * (1 + 1 / ((D : ℚ) + 1)) ≤ 2 := by
    classical
    choose d hd using tuple_gap
    let D := (Finset.range (K+1)).sup d
    refine ⟨D, ?_⟩
    intro P f hk hf
    dsimp only
    intro hv
    let e : (↑P : Type) ≃ Fin P.card := Fintype.equivFinOfCardEq (by simp)
    let x (i : Fin P.card) := f (e.symm i) - 1
    have hprod : ∏ i, (1 + 1 / ((x i : ℚ)+1)) = ∏ p ∈ P, (1 + 1 / (f p : ℚ)) := by
      calc _ = ∏ p : P, (1 + 1 / (f p : ℚ)) := by
             apply Fintype.prod_equiv e.symm
             intro i
             have h := hf (e.symm i) (e.symm i).property
             dsimp [x]
             rw [Nat.cast_sub (by omega : 1 ≤ f (e.symm i)), Nat.cast_one, sub_add_cancel]
           _ = _ := Finset.prod_coe_sort P (fun p : ℕ => 1 + 1 / (f p : ℚ))
    have hh := hd P.card x (hprod ▸ hv)
    rw [hprod] at hh
    have hnat : d P.card ≤ D := Finset.le_sup (Finset.mem_range.mpr (by omega))
    have hrat : (d P.card : ℚ) ≤ (D : ℚ) := by exact_mod_cast hnat
    have hp : 1 / ((D:ℚ)+1) ≤ 1 / ((d P.card:ℚ)+1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    exact (mul_le_mul_of_nonneg_left (add_le_add_right hp 1)
      (Finset.prod_nonneg (fun p _ => by positivity))).trans hh

  -- A fixed prefix c has at most c retained repeated bases, and the other
  -- retained components are the prime 2 and at most k simple odd primes.
  have shrink (d : ℕ) :
      (1+1/(((4*(d+1) : ℕ) : ℚ)+1))*(1+1/(((4*(d+1) : ℕ) : ℚ)+1))
        ≤ 1+1/((d:ℚ)+1) := by
    push_cast
    have h : 0 < (d:ℚ)+1 := by positivity
    have h4 : 0 < 4*((d:ℚ)+1)+1 := by positivity
    field_simp
    nlinarith [sq_nonneg (d:ℚ)]


  have balance_weight {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
      ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℚ) ^ n.factorization p) = 2 := by
    have hpos := hn.2
    have hs := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul hn
    have hN : (∏ p ∈ n.primeFactors, (p : ℚ)^n.factorization p) = n := by
      exact_mod_cast OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_primeFactors_pow_self hpos.ne'
    have hSigma : (∏ p ∈ n.primeFactors, (1 + (p : ℚ)^n.factorization p)) = 2*n := by
      exact_mod_cast hs
    calc ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℚ)^n.factorization p)
        = ∏ p ∈ n.primeFactors, ((1 + (p : ℚ)^n.factorization p) / (p : ℚ)^n.factorization p) := by
            apply Finset.prod_congr rfl
            intro p hp
            have hq : (0 : ℚ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
            rw [add_div, div_self (pow_pos hq _).ne', add_comm]
      _ = 2 := by
            rw [Finset.prod_div_distrib, hSigma, hN]
            have : (0 : ℚ) < n := by exact_mod_cast hpos
            field_simp



  have concentration (B K : ℕ) : ∃ Y A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      (core n).card ≤ B → A < n.factorization 2 →
      K < ((simple n).filter (fun p => p ≤ Y)).card := by
    classical
    obtain ⟨d,hd⟩ := bounded_count (B+K)
    let t := 4*(d+1)
    obtain ⟨Y,hY⟩ := tail_product B t
    refine ⟨Y,t+1,?_⟩
    intro n hn hcore ha
    by_contra! low
    let L := (simple n).filter (fun p => p ≤ Y)
    let C := core n ∪ L
    let T := (simple n).filter (fun p => Y<p)
    let f := fun p : ℕ => 1+1/(p:ℚ)^n.factorization p
    let s := C.prod f
    let v := T.prod f
    have h2 : 2∈n.primeFactors := Nat.mem_primeFactors.mpr
      ⟨Nat.prime_two,Nat.dvd_of_factorization_pos (by omega), hn.2.ne'⟩
    have dis : Disjoint C T := by
      refine disjoint_left.mpr ?_
      intro p hp ht
      obtain ⟨hs,hh⟩ := mem_filter.mp ht
      rcases mem_union.mp hp with hc | hl
      · exact (mem_filter.mp hc).2.2 (mem_filter.mp hs).2.2
      · exact (Nat.not_le_of_gt hh) (mem_filter.mp hl).2
    have un : C ∪ T = n.primeFactors.erase 2 := by
      ext p
      simp only [C,L,T,simple,core,mem_union,mem_erase,mem_filter]
      by_cases e : n.factorization p=1 <;> by_cases m : p≤Y <;> grind
    have csub : C ⊆ n.primeFactors := fun p hp => by
      exact mem_of_mem_erase (un ▸ mem_union_left T hp)
    have one (p : ℕ) : 1≤f p := le_add_of_nonneg_right (by positivity)
    have sp : 0<s := prod_pos fun p _ => zero_lt_one.trans_le (one p)
    have vp : 1≤v := one_le_prod fun p _ => one p
    have two : 1 < f 2 := by dsimp [f]; exact lt_add_of_pos_right _ (by positivity)
    have split : s*(v*f 2)=2 := by
      change C.prod f*(T.prod f*f 2)=2
      rw [←mul_assoc,←prod_union dis,un,prod_erase_mul _ _ h2]
      exact balance_weight hn
    have below : s<2 := by
      rw [←split]
      exact lt_mul_of_one_lt_right sp (lt_of_lt_of_le two (le_mul_of_one_le_left (zero_lt_one.trans two).le vp))
    have card : C.card ≤ B+K := (Finset.card_union_le _ _).trans (Nat.add_le_add hcore low)
    have use := hd C (fun p => p^n.factorization p) card (fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (csub hp)).pos _)
    have gap : s*(1+1/((d:ℚ)+1)) ≤ 2 := by
      simpa only [Nat.cast_pow] using use (by simpa only [Nat.cast_pow] using below)
    have tails : v ≤ 1+1/((t:ℚ)+1) := by
      have eq : v = ∏ p∈T,(1+1/(p:ℚ)) := by
        apply prod_congr rfl
        intro p hp
        have e := (mem_filter.mp (mem_filter.mp hp).1).2.2
        simp [f,e]
      rw [eq]; exact hY n hn hcore
    have bin : f 2 < 1+1/((t:ℚ)+1) := by
      change 1+1/(2:ℚ)^n.factorization 2 < _
      apply add_lt_add_right
      apply one_div_lt_one_div_of_lt (by positivity)
      exact_mod_cast ha.trans (n.factorization 2).lt_two_pow_self
    have stric : v*f 2 < (1+1/((t:ℚ)+1))*(1+1/((t:ℚ)+1)) :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_left bin (zero_lt_one.trans_le vp))
        (mul_le_mul_of_nonneg_right tails (by positivity))
    have bad := mul_lt_mul_of_pos_left (stric.trans_le (shrink d)) sp
    linarith only [bad,gap,split]

  exact concentration B K

theorem unique_parent {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    let P := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z=1)
    ∀ c ∈ P, ∀ p ∈ P, ∀ q ∈ P, c ∣ p+1 → c ∣ q+1 → p=q := by
  classical
  intro P
  let R := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z≠1)
  have hR (p : ℕ) : p∈R ↔ p.Prime ∧ p≠2 ∧ p^2∣n := by
    constructor
    · intro hp
      obtain ⟨hm,h2,hneq⟩ := Finset.mem_filter.mp hp
      have pr := Nat.prime_of_mem_primeFactors hm
      have pos := pr.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hm)
      exact ⟨pr,h2,(pr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩
    · rintro ⟨pr,h2,hd⟩
      have d := (pr.pow_dvd_iff_le_factorization hn.2.ne').mp hd
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,Nat.dvd_of_factorization_pos (by omega),hn.2.ne'⟩,h2,by omega⟩
  have peq : P=(n.primeFactors.erase 2).filter (fun p => p∉R) := by
    ext p
    simp only [P,R,Finset.mem_filter,Finset.mem_erase]
    tauto
  have unq := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3.simple_unique hn hR
  rw [←peq] at unq
  exact unq


open Filter Finset

theorem coherent_on (u : Ultrafilter ℕ) (P : ℕ → Finset ℕ) (F : Finset ℕ) :
    ∀ᶠ n in u, ∀ p ∈ F, p ∈ P n ↔ ∀ᶠ j in u, p ∈ P j := by
  classical
  apply (Filter.eventually_all_finset F).mpr
  intro p _
  by_cases h : ∀ᶠ j in u, p ∈ P j
  · filter_upwards [h] with n hn using ⟨fun _ => h,fun _ => hn⟩
  · have e := u.eventually_not.mpr h
    filter_upwards [e] with n hn using ⟨fun x => (hn x).elim,fun x => (h x).elim⟩

theorem infinite_limit (u : Ultrafilter ℕ) (P : ℕ → Finset ℕ)
    (many : ∀ k : ℕ, ∃ Y : ℕ, ∀ᶠ i in u, k < ((P i).filter (fun p => p ≤ Y)).card) :
    {p : ℕ | ∀ᶠ i in u, p ∈ P i}.Infinite := by
  classical
  intro hf
  let L := hf.toFinset
  obtain ⟨Y,hy⟩ := many L.card
  obtain ⟨i,hi,agree⟩ := (hy.and (coherent_on u P (range (Y+1)))).exists
  have sub : (P i).filter (fun p => p ≤ Y) ⊆ L := by
    intro p hp
    obtain ⟨hpi,le⟩ := mem_filter.mp hp
    exact hf.mem_toFinset.mpr ((agree p (mem_range.mpr (by omega))).mp hpi)
  exact (Nat.not_lt_of_ge (card_le_card sub)) hi

theorem finite_roots (u : Ultrafilter ℕ) (P : ℕ → Finset ℕ) (W : ℕ)
    (hw : ∀ n, ((P n).filter (fun p => ∀ c ∈ P n, ¬ c ∣ p+1)).card ≤ W) :
    let V := {p : ℕ | ∀ᶠ i in u, p ∈ P i}
    {p ∈ V | ∀ c ∈ V, ¬c ∣ p+1}.Finite := by
  classical
  intro V
  by_contra inf
  obtain ⟨T,hT,hcount⟩ := Set.Infinite.exists_subset_card_eq inf (W+1)
  have every : ∀ p∈T, ∀ᶠ n in u, p ∈ (P n).filter (fun p => ∀ c ∈ P n, ¬c ∣ p+1) := by
    intro p hp
    have root := hT (show p ∈ (T : Set ℕ) from hp)
    filter_upwards [show ∀ᶠ n in u, p ∈ P n from root.1,
      coherent_on u P (range (p+2))] with n hm ha
    refine mem_filter.mpr ⟨hm,fun c hc hd => ?_⟩
    have cle := Nat.le_of_dvd (Nat.succ_pos _) hd
    exact root.2 c ((ha c (mem_range.mpr (by omega))).mp hc) hd
  obtain ⟨n,hn⟩ := ((Filter.eventually_all_finset T).mpr every).exists
  have bound := (card_le_card hn).trans (hw n)
  omega

theorem ray_from_forest (V : Set ℕ) (hi : V.Infinite)
    (roots : {p ∈ V | ∀ c ∈ V, ¬c ∣ p+1}.Finite)
    (rise : ∀ c ∈ V, ∀ p ∈ V, c ∣ p+1 → c<p)
    (unique : ∀ c ∈ V, ∀ p ∈ V, ∀ q ∈ V, c ∣ p+1 → c ∣ q+1 → p=q) :
    ∃ f : ℕ → ℕ, (∀ i, f i ∈ V) ∧ ∀ i, f i ∣ f (i+1)+1 := by
  classical
  let up (c : ℕ) := if h : ∃ p∈V, c ∣ p+1 then h.choose else c
  have up_eq {c p} (hc : c∈V) (hp : p∈V) (hd : c ∣ p+1) : up c=p := by
    have h : ∃ q∈V, c ∣ q+1 := ⟨p,hp,hd⟩
    exact (dif_pos h).trans (unique c hc _ h.choose_spec.1 p hp h.choose_spec.2 hd)
  let T := roots.toFinset
  have cover (p : ℕ) : p∈V → ∃ t∈T, ∃ k : ℕ, up^[k] t=p ∧
      (∀ i ≤ k, up^[i] t ∈ V) ∧ ∀ i < k, up^[i] t ∣ up^[i+1] t+1 := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      intro hp
      by_cases ht : ∀ c∈V, ¬c ∣ p+1
      · exact ⟨p,roots.mem_toFinset.mpr ⟨hp,ht⟩,0,rfl,by simpa using hp,by simp⟩
      push Not at ht
      obtain ⟨c,hc,hd⟩ := ht
      obtain ⟨t,ht,k,he,hm,hs⟩ := ih c (rise c hc p hp hd) hc
      have next : up^[k+1] t=p := by rw [Function.iterate_succ_apply',he,up_eq hc hp hd]
      refine ⟨t,ht,k+1,next,?_,?_⟩
      · intro i h
        by_cases old : i≤k
        · exact hm i old
        · simpa [show i=k+1 by omega,next] using hp
      · intro i h
        by_cases old : i<k
        · exact hs i old
        · simpa [show i=k by omega,he,next] using hd
  by_contra noRay
  have cap (t : ℕ) : ∃ m : ℕ, up^[m] t ∉ V ∨ ¬ up^[m] t ∣ up^[m+1] t+1 := by
    by_contra! h
    exact noRay ⟨fun i => up^[i] t,fun i => (h i).1,fun i => (h i).2⟩
  choose m hm using cap
  let F := T.biUnion (fun t => (range (m t+1)).image (fun i => up^[i] t))
  apply hi
  apply F.finite_toSet.subset
  intro p hp
  obtain ⟨t,ht,k,he,mem,edges⟩ := cover p hp
  have bound : k ≤ m t := by
    by_contra! h
    exact (hm t).elim (fun neg => neg (mem _ h.le)) (fun neg => neg (edges _ h))
  exact mem_biUnion.mpr ⟨t,ht,mem_image.mpr ⟨k,mem_range.mpr (by omega),he⟩⟩

theorem coherent_ray (P : ℕ → Finset ℕ) (W : ℕ)
    (many : ∀ k : ℕ, ∃ Y A : ℕ, ∀ i ≥ A, k < ((P i).filter (fun p => p ≤ Y)).card)
    (width : ∀ i, ((P i).filter (fun p => ∀ c ∈ P i, ¬c ∣ p+1)).card ≤ W)
    (rise : ∀ i, ∀ c ∈ P i, ∀ p ∈ P i, c ∣ p+1 → c<p)
    (unique : ∀ i, ∀ c ∈ P i, ∀ p ∈ P i, ∀ q ∈ P i, c ∣ p+1 → c ∣ q+1 → p=q) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ (∀ i, f i ∣ f (i+1)+1) ∧
      ∀ k A : ℕ, ∃ n ≥ A, ∀ j ≤ k, f j ∈ P n := by
  classical
  let u := hyperfilter ℕ
  let V := {p : ℕ | ∀ᶠ i in u, p ∈ P i}
  have ev (A : ℕ) : ∀ᶠ i in u, A ≤ i := Nat.hyperfilter_le_atTop (eventually_ge_atTop A)
  have nodes : V.Infinite := infinite_limit u P (fun k => by
    obtain ⟨Y,A,h⟩ := many k
    exact ⟨Y,(ev A).mono h⟩)
  have rising (c : ℕ) (hc : c ∈ V) (p : ℕ) (hp : p ∈ V) (d : c ∣ p+1) : c < p := by
    obtain ⟨i,a,b⟩ := (hc.and hp).exists
    exact rise i c a p b d
  have single (c : ℕ) (hc : c ∈ V) (p : ℕ) (hp : p ∈ V) (q : ℕ) (hq : q ∈ V)
      (d : c ∣ p+1) (e : c ∣ q+1) : p=q := by
    obtain ⟨i,a,b,g⟩ := (hc.and (hp.and hq)).exists
    exact unique i c a p b q g d e
  obtain ⟨f,mem,edge⟩ := ray_from_forest V nodes (finite_roots u P W width) rising single
  refine ⟨f,strictMono_nat_of_lt_succ (fun i => rising _ (mem i) _ (mem _) (edge i)),edge,?_⟩
  intro k A
  have allMem : ∀ᶠ n in u, ∀ j ∈ Finset.range (k+1), f j ∈ P n :=
    (Filter.eventually_all_finset _).mpr (fun j _ => mem j)
  obtain ⟨n,ha,good⟩ := ((ev A).and allMem).exists
  exact ⟨n,ha,fun j hj => good j (Finset.mem_range.mpr (by omega))⟩



theorem aperiodic (f m : ℕ → ℕ) (pr : ∀ j, (f j).Prime) (inc : StrictMono f)
    (edge : ∀ j, f (j+1)+1=m j*f j) (M : ℕ) (bound : ∀ j, m j ≤ M)
    (N d : ℕ) (hd : 0<d) : ∃ j ≥ N, m (j+d) ≠ m j := by
  classical
  by_contra! per
  let s := N+M+1
  let p := f s
  have pp : p.Prime := pr s
  let : Fact p.Prime := ⟨pp⟩
  have big : M < p := by have := inc.id_le s; dsimp [p,s] at *; omega
  have mulper (i k : ℕ) : m (s+i+k*d)=m (s+i) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,← Nat.add_assoc,per _ (by dsimp [s]; omega),ih]
  have nz (i : ℕ) : (m i : ZMod p) ≠ 0 := by
    intro h
    have dv := (ZMod.natCast_eq_zero_iff ..).mp h
    have pos : 0 < m i := by
      by_contra! z
      have e := edge i
      rw [show m i=0 by omega,zero_mul] at e
      omega
    exact (Nat.not_lt_of_ge (Nat.le_of_dvd pos dv)) ((bound i).trans_lt big)
  let g := fun i : ℕ => (f (s+i) : ZMod p)
  have step (i : ℕ) : g (i+1)+1=(m (s+i):ZMod p)*g i := by
    have e := congrArg (Nat.cast : ℕ → ZMod p) (edge (s+i))
    simpa [g,Nat.add_assoc] using e
  have rewind (k a : ℕ) : g a = g (a+k*d) → g 0 = g (k*d) := by
    induction a with
    | zero => simp
    | succ a ih =>
      intro eq
      apply ih
      have e := step a
      have e' := step (a+k*d)
      rw [←Nat.add_assoc,mulper] at e'
      rw [show a+1+k*d = a+k*d+1 by omega] at eq
      exact mul_left_cancel₀ (nz (s+a)) (e.symm.trans ((congrArg (fun x : ZMod p => x+1) eq).trans e'))
  obtain ⟨i,j,ne,he⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => g (i*d))
  wlog lt : i<j generalizing i j
  · exact this j i ne.symm he.symm (by omega)
  let k := j-i
  have off : i*d+k*d=j*d := by rw [←Nat.add_mul]; congr 1; dsimp [k]; omega
  have hz := rewind k (i*d) (by rwa [off])
  have base : g 0=0 := by
    change (f (s+0) : ZMod p)=0
    rw [Nat.add_zero]
    exact (ZMod.natCast_eq_zero_iff ..).mpr dvd_rfl
  have eqn := (ZMod.natCast_eq_zero_iff (f (s+k*d)) p).mp (hz.symm.trans base)
  have eqprime := (Nat.prime_dvd_prime_iff_eq pp (pr _)).mp eqn
  have pos : 0 < k*d := Nat.mul_pos (by dsimp [k]; omega) hd
  exact (inc (show s<s+k*d by omega)).ne eqprime

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3.H3 := by
  classical
  intro h₁ h₂ q B W
  let S := fun n : ℕ => n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z≠1)
  let P := fun n : ℕ => n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z=1)
  let good := fun n : ℕ => Erdos1052.IsUnitaryPerfect n ∧ 3 ∈ S n ∧ q ∈ S n ∧ q≠3 ∧ (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ),
      n.factorization 3 % (2 * d) = d) ∧ (S n).card ≤ B ∧
    ((P n).filter (fun z => ∀ c ∈ P n, ¬c ∣ z+1)).card ≤ W
  have prime {n p : ℕ} (h : p ∈ P n) : p.Prime ∧ p≠2 ∧ n.factorization p=1 :=
    ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  have rise (n : ℕ) (_ : good n) (c : ℕ) (hc : c ∈ P n) (z : ℕ) (hz : z ∈ P n) (d : c ∣ z+1) : c < z := by
    have pc := prime hc
    have pz := prime hz
    have dbl := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le pc.1 pc.2.1 pz.1 pz.2.1 d
    have := pc.1.two_le
    omega
  have bounded : ∃ A : ℕ, ∀ n, good n → n.factorization 2 ≤ A := by
    by_contra! unbounded
    choose x gx hx using unbounded
    obtain ⟨f,mono,edges,realize⟩ := coherent_ray (fun i => P (x i)) W (fun k => by
      obtain ⟨Y,A,h⟩ := concentrate B k
      exact ⟨Y,A,fun i hi => h _ (gx i).1 (gx i).2.2.2.2.2.1 (hi.trans_lt (hx i))⟩)
      (fun i => (gx i).2.2.2.2.2.2) (fun i => rise (x i) (gx i))
      (fun i => unique_parent (gx i).1)
    have pr (j : ℕ) : (f j).Prime := by
      obtain ⟨i,_,h⟩ := realize j 0
      exact (prime (h j le_rfl)).1
    choose m hm using edges
    have eq (j : ℕ) : f (j+1)+1=m j*f j := (hm j).trans (Nat.mul_comm ..)
    have excluded : ∃ k A : ℕ, ∀ n, good n → A < n.factorization 2 →
        ∃ j ≤ k, f j ∉ P n := by
      have finish (k A : ℕ) (h : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
          3 ∈ S n → q ∈ S n → q≠3 → (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ),
      n.factorization 3 % (2 * d) = d) → (S n).card ≤ B →
          ((P n).filter (fun z => ∀ c∈P n, ¬c∣z+1)).card ≤ W →
          A < n.factorization 2 → ∃ j ≤ k, f j ∉ P n) :
          ∀ n, good n → A < n.factorization 2 → ∃ j ≤ k, f j ∉ P n := by
        rintro n ⟨up,t,qm,nq,tab,core,width⟩ ha
        exact h n up t qm nq tab core width ha
      by_cases cap : ∃ M, ∀ j, m j ≤ M
      · obtain ⟨M,hm⟩ := cap
        obtain ⟨k,A,h⟩ := h₁ q B W f m M mono pr eq hm (aperiodic f m pr mono eq M hm)
        exact ⟨k,A,finish k A h⟩
      · push Not at cap
        obtain ⟨k,A,h⟩ := h₂ q B W f m mono pr eq cap
        exact ⟨k,A,finish k A h⟩
    obtain ⟨k,A,h⟩ := excluded
    obtain ⟨i,hi,contains⟩ := realize k A
    obtain ⟨j,hj,absent⟩ := h (x i) (gx i) (hi.trans_lt (hx i))
    exact absent (contains j hj)
  obtain ⟨A,limit⟩ := bounded
  refine ⟨A,?_⟩
  intro n up U hU ht hq nq tab hb
  dsimp only
  intro hw f k hm he
  have eqU : U=S n := by
    ext p
    rw [hU]
    constructor
    · rintro ⟨pr,h2,hd⟩
      have d := (pr.pow_dvd_iff_le_factorization up.2.ne').mp hd
      exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,Nat.dvd_of_factorization_pos (by omega),up.2.ne'⟩,h2,by omega⟩
    · intro hp
      obtain ⟨hp,h2,he⟩ := mem_filter.mp hp
      have pr := Nat.prime_of_mem_primeFactors hp
      have pos := pr.factorization_pos_of_dvd up.2.ne' (Nat.dvd_of_mem_primeFactors hp)
      exact ⟨pr,h2,(pr.pow_dvd_iff_le_factorization up.2.ne').mpr (by omega)⟩
  subst U
  have eqP : (n.primeFactors.erase 2).filter (fun z => z∉S n) = P n := by
    ext z
    simp only [P,S,Finset.mem_filter,Finset.mem_erase]
    tauto
  rw [eqP] at hw hm
  have gn : good n := ⟨up,ht,hq,nq,tab,hb,hw⟩
  have cap := limit n gn
  have card := OMA.R_Erdos1052_erdos_1052_R1.card_odd_primeFactors_le up
  rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact2_eq] at card
  have pc := (Finset.card_le_card (show P n ⊆ n.primeFactors.filter (fun z => z≠2) from
    fun p h => mem_filter.mpr ⟨(mem_filter.mp h).1,(prime h).2.1⟩)).trans card
  have mono : StrictMonoOn f (Set.Iic k) := strictMonoOn_Iic_of_lt_succ
    (fun i hi => rise n gn _ (hm i (by omega)) _ (hm (i+1) (by omega)) (he i hi))
  have inj := Finset.card_le_card_of_injOn (s:=Finset.range (k+1)) (t:=P n) f
    (fun i hi => hm i (by have := Finset.mem_range.mp hi; omega))
    (fun i hi j hj eq => mono.injOn (show i ≤ k by have := Finset.mem_range.mp hi; omega)
      (show j ≤ k by have := Finset.mem_range.mp hj; omega) eq)
  rw [Finset.card_range] at inj
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R3
