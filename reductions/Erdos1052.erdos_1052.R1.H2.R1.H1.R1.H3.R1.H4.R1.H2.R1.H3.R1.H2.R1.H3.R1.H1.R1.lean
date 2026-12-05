import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1

/-!
For a three-free unitary perfect number, consider the simple odd primes at most
the cardinality of the full simple support. A terminal simple prime p has no
simple prime factor in p+1. When the full cardinality exceeds a fixed absolute
threshold, at least three distinct repeated primes outside
{5,17,29,137,653,1361,18257,354689} divide these small terminal successors.

For any two additional repeated primes the sum of the reciprocals of the even
integers supported on the resulting basis is bounded by an Euler product.
Subtracting certified finite samples, including composite predecessors,
bounds the remaining terminal product. An integer recurrence accumulates lower reciprocal sums and upper potential
products in units of one hundred millionth. Each row checks the divisibility
and both rounded updates in the kernel. The 29 cases give a uniform upper
bound 1815/1000 on this product if those two extra primes suffice.
The uniformly negligible tail above the cardinality threshold, the prime
square product and unitary perfection exclude this bound.

The finite forest potential and square compensation are from #74597;
the Chebyshev tail estimate is from #66060. For each pair the sum of 1/(p+1) over escaping small terminals is at least
1/1000. The two remaining cases distinguish
two exterior targets at one terminal from targets at distinct terminals.
-/
namespace SmallPrimeMass
open Finset

private def euler (p : ℕ) : ℚ := (p : ℚ) / (p - 1 : ℚ)

theorem euler_one {p : ℕ} (hp : 2 ≤ p) : 1 ≤ euler p := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  exact (le_div_iff₀ (by linarith : 0 < (p:ℚ)-1)).mpr (by linarith)

private theorem divisor_mass (n : ℕ) (hn : n ≠ 0) :
    (∑ d ∈ n.divisors, 1 / (d:ℚ)) ≤ ∏ p ∈ n.primeFactors, euler p := by
  have npos : (0:ℚ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have flip : (∑ d ∈ n.divisors, 1 / (d:ℚ)) =
      (∑ d ∈ n.divisors, (d:ℚ)) / n := by
    rw [Finset.sum_div]
    calc
      _ = ∑ d ∈ n.divisors, ((n / d : ℕ):ℚ) / n := by
        apply sum_congr rfl
        intro d hd
        have h := Nat.mem_divisors.mp hd
        have dp : (0:ℚ)<d := by exact_mod_cast Nat.pos_of_mem_divisors hd
        rw [Nat.cast_div h.1 (ne_of_gt dp)]
        field_simp
      _ = _ := by rw [Nat.sum_div_divisors n (fun d : ℕ => (d:ℚ) / n)]
  have ns : (∑ d ∈ n.divisors, (d:ℚ)) =
      ∏ p ∈ n.primeFactors, ∑ k ∈ range (n.factorization p+1), (p:ℚ)^k := by
    have z := congrArg (fun v : ℕ => (v:ℚ)) (Nat.sum_divisors hn)
    push_cast at z
    exact z
  have nd : (∏ p ∈ n.primeFactors, (p:ℚ)^n.factorization p) = n := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm
  rw [flip, ns, ← nd, ← Finset.prod_div_distrib]
  apply prod_le_prod (fun p hp => by positivity)
  intro p hp
  have p2 : (2:ℚ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  let k := n.factorization p
  change (∑ i ∈ range (k+1), (p:ℚ)^i)/(p:ℚ)^k ≤ (p:ℚ)/((p:ℚ)-1)
  apply (div_le_div_iff₀ (by positivity) (by linarith)).mpr
  have hg := geom_sum_mul (p:ℚ) (k+1)
  rw [pow_succ] at hg
  linarith [mul_comm ((p:ℚ)^k) (p:ℚ)]

theorem smooth_mass (D A : Finset ℕ) (hA : ∀ r∈A, 2≤r)
    (hD : ∀ d∈D, 0<d ∧ d.primeFactors⊆A) :
    (∑ d∈D, 1/(d:ℚ)) ≤ ∏ r∈A, euler r := by
  let N := ∏ d∈D,d
  have hn : 0<N := prod_pos (fun d hd => (hD d hd).1)
  have sub : D⊆N.divisors := fun d hd => Nat.mem_divisors.mpr ⟨dvd_prod_of_mem id hd,hn.ne'⟩
  have sp : N.primeFactors⊆A := by
    intro r hr
    obtain ⟨d,hd,dv⟩ := ((Nat.prime_of_mem_primeFactors hr).prime.dvd_finsetProd_iff _).mp
      (Nat.dvd_of_mem_primeFactors hr)
    exact (hD d hd).2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hr,dv,(hD d hd).1.ne'⟩)
  exact (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans
    ((divisor_mass N hn.ne').trans (prod_le_prod_of_subset_of_one_le sp
      (fun r hr => (euler_one (hA r (sp hr))).trans' (by norm_num))
      (fun r hr _ => euler_one (hA r hr))))

theorem even_mass (D A : Finset ℕ) (hA : ∀ r∈A, 2≤r)
    (hD : ∀ d∈D, 0<d ∧ 2∣d ∧ d.primeFactors⊆A) :
    2*(∑ d∈D, 1/(d:ℚ)) ≤ ∏ r∈A, euler r := by
  let f (d : ℕ) := d/2
  have twice (d : ℕ) (h : d∈D) : 2*f d=d := Nat.mul_div_cancel' (hD d h).2.1
  have inj : Set.InjOn f (D : Set ℕ) := by
    intro d hd t ht he
    exact (twice d hd).symm.trans ((congrArg (2*·) he).trans (twice t ht))
  have h := smooth_mass (D.image f) A hA (by
    intro y hy
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hy
    have rd := twice d hd
    have pd := (hD d hd).1
    refine ⟨by omega,?_⟩
    intro r hr
    exact (hD d hd).2.2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hr,
      (Nat.dvd_of_mem_primeFactors hr).trans ⟨2,by simpa [mul_comm] using rd.symm⟩,pd.ne'⟩))
  rw [sum_image inj] at h
  rw [mul_sum]
  convert h using 1
  apply sum_congr rfl
  intro d hd
  have hc : (2:ℚ)*(f d:ℚ)=d := by exact_mod_cast twice d hd
  have dd : (0:ℚ)<d := by exact_mod_cast (hD d hd).1
  have fd : (0:ℚ)<f d := by linarith
  field_simp
  linarith

end SmallPrimeMass


namespace SmallPrimeMass
open Finset

theorem tail_gain (K : ℕ) (hK : 1 < K)
    (sparse : ∃ N : ℕ, ∀ P : Finset ℕ, (∀p∈P,p.Prime) → N≤P.card →
      (K:ℚ)*(1-∏p∈P.filter (fun p => P.card < p), ((p:ℚ)/(p+1:ℚ)))≤1) :
    ∃ N : ℕ, ∀ P : Finset ℕ, (∀p∈P,p.Prime) → N≤P.card →
      ∀ T ⊆ P.filter (fun p => P.card < p), ∀ G : ℕ → ℚ,
      (∀p∈T, 5≤p ∧ 0≤G p ∧ G p≤((p:ℚ)+1)/((p:ℚ)-1)) →
      (∏p∈T,G p) ≤ ((K:ℚ)/(K-1:ℚ))^3 := by
  obtain ⟨N,hN⟩ := sparse
  refine ⟨N,?_⟩
  intro P hP big T sub G hG
  let V := P.filter (fun p => P.card < p)
  let f (p : ℕ) : ℚ := ((p:ℚ)+1)/p
  have pf (p : ℕ) (hp : p∈V) : (0:ℚ)<p := by
    exact_mod_cast (hP p (mem_filter.mp hp).1).pos
  have one (p : ℕ) (hp : p∈V) : 1≤f p := (le_div_iff₀ (pf p hp)).mpr (by linarith)
  have pos : 0<∏p∈V,f p := prod_pos (fun p hp => lt_of_lt_of_le zero_lt_one (one p hp))
  have kval : (1:ℚ)<K := by exact_mod_cast hK
  have inv (p : ℕ) (hp : p∈V) : (p:ℚ)/(p+1:ℚ)=(f p)⁻¹ := by simp [f]
  have old := hN P hP big
  change (K:ℚ)*(1-∏p∈V,((p:ℚ)/(p+1:ℚ)))≤1 at old
  rw [prod_congr rfl inv,prod_inv_distrib] at old
  have low : ((K:ℚ)-1)*(∏p∈V,f p) ≤ K := by
    have a : ((K:ℚ)-1) ≤ (K:ℚ)/(∏p∈V,f p) := by
      rw [div_eq_mul_inv]; linarith
    exact (le_div_iff₀ pos).mp a
  have total : (∏p∈V,f p) ≤ (K:ℚ)/(K-1:ℚ) :=
    (le_div_iff₀ (by linarith)).mpr (by rwa [mul_comm])
  calc
    _ ≤ ∏p∈T,(f p)^3 := by
      apply prod_le_prod (fun p hp => (hG p hp).2.1)
      intro p hp
      apply (hG p hp).2.2.trans
      have five : (5:ℚ) ≤ p := by exact_mod_cast (hG p hp).1
      dsimp [f]
      rw [div_pow]
      apply (div_le_div_iff₀ (by linarith) (by positivity)).mpr
      nlinarith [sq_nonneg (p:ℚ),mul_nonneg (sq_nonneg (p:ℚ)) (show (0:ℚ)≤p-2 by linarith)]
    _ = (∏p∈T,f p)^3 := prod_pow .. 
    _ ≤ (∏p∈V,f p)^3 := by
      apply pow_le_pow_left₀ (prod_nonneg (fun p hp => (one p (sub hp)).trans' (by norm_num)))
      exact prod_le_prod_of_subset_of_one_le sub
        (fun p hp => (one p (sub hp)).trans' (by norm_num)) (fun p hp _ => one p hp)
    _ ≤ ((K:ℚ)/(K-1:ℚ))^3 := pow_le_pow_left₀ pos.le total _

end SmallPrimeMass


namespace SmallPrimeMass
open Finset

private def ordinary (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)
private def cap (p : ℕ) : ℚ :=
  if p=7 then 12134400/10000000 else
  if p=13 then 10835000/10000000 else
  if p=19 then 10933200/10000000 else
  if p=37 then 10414707/10000000 else
  if p=43 then 10271845/10000000 else
  if p=67 then 10174830/10000000 else
  if p=73 then 10148043/10000000 else
  if p=103 then 10119936/10000000 else ordinary p

private def smallFactors : Finset ℕ := {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89}

private def screened (p : ℕ) : Prop := p∈smallFactors ∨ Nat.Coprime p 23768741896345550770650537601358310
private instance (p : ℕ) : Decidable (screened p) := by unfold screened; infer_instance

private theorem pass {p : ℕ} (pr : p.Prime) : screened p := by
  by_cases h : p∈smallFactors
  · exact Or.inl h
  · apply Or.inr
    apply pr.coprime_iff_not_dvd.mpr
    intro dv
    have eq : (∏q∈smallFactors,q)=23768741896345550770650537601358310 := by decide +kernel
    rw [←eq] at dv
    obtain ⟨q,hq,div⟩ := (pr.prime.dvd_finsetProd_iff _).mp dv
    have qp := (by decide : ∀r∈smallFactors,r.Prime) q hq
    exact h (((Nat.prime_dvd_prime_iff_eq pr qp).mp div).symm ▸ hq)

private def headTerm (A : Finset ℕ) (d : ℕ) : ℚ :=
  let p := d-1
  if 5≤p ∧ screened p ∧ p%3=1 ∧ p∉A then cap p else 1

private theorem head_one (A : Finset ℕ) (d : ℕ) : 1≤headTerm A d := by
  dsimp [headTerm]
  split_ifs with h
  · have dp : (5:ℚ) ≤ (↑(d-1 : ℕ) : ℚ) := by exact_mod_cast h.1
    unfold cap
    split_ifs <;> try norm_num
    exact (le_div_iff₀ (by linarith : 0 < ((d-1 : ℕ):ℚ)-1)).mpr (by linarith)
  · rfl

private theorem loss (T : Finset ℕ) (hT : ∀p∈T, 5≤p) :
    (1-∑ p∈T, 2/((p:ℚ)+1))*(∏p∈T,ordinary p) ≤ 1 := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert p T hp ih =>
    let s : ℚ := ∑ r∈T, 2/((r:ℚ)+1)
    let V : ℚ := ∏ r∈T, ordinary r
    have pr : (5:ℚ) ≤ p := by exact_mod_cast hT p (mem_insert_self ..)
    have h := ih (fun r hr => hT r (mem_insert_of_mem hr))
    change (1-s)*V≤1 at h
    have vs : 0≤V := prod_nonneg (fun r hr => by
      have a : (5:ℚ) ≤ r := by exact_mod_cast hT r (mem_insert_of_mem hr)
      exact div_nonneg (by linarith) (by linarith))
    have ps : 0≤ordinary p := div_nonneg (by linarith) (by linarith)
    have ss : 0 ≤ s := sum_nonneg (fun r _ => by positivity)
    have sub : 1-(2/((p:ℚ)+1)+s) ≤ (1-s)*(1-2/((p:ℚ)+1)) := by
      nlinarith only [mul_nonneg ss (show (0:ℚ)≤2/((p:ℚ)+1) by positivity)]
    have cancel : (1-2/((p:ℚ)+1))*ordinary p=1 := by
      unfold ordinary
      field_simp [show (p:ℚ)-1≠0 by linarith]
      ring
    rw [sum_insert hp,prod_insert hp]
    change (1-(2/((p:ℚ)+1)+s))*(ordinary p*V)≤1
    apply (mul_le_mul_of_nonneg_right sub (mul_nonneg ps vs)).trans
    calc (1-s)*(1-2/((p:ℚ)+1))*(ordinary p*V)
          = ((1-s)*V)*((1-2/((p:ℚ)+1))*ordinary p) := by ring
      _ ≤ 1 := by rw [cancel,mul_one]; exact h

theorem certify (U A B D : Finset ℕ) (G : ℕ → ℚ) (M : ℚ)
    (ha : ∀ r∈A, 2≤r)
    (hs : ∀ d∈D, 0<d ∧ 2∣d ∧ d.primeFactors⊆A)
    (hu : ∀ p∈U, 5≤p ∧ p.Prime ∧ p%3=1 ∧ p∉B ∧ (p+1).primeFactors⊆A)
    (g0 : ∀ p∈U, 0≤G p) (gc : ∀ p∈U, G p≤cap p)
    (go : ∀ p∈U, G p≤ordinary p)
    (hm : (∏ r∈A,euler r)≤M)
    (cert : (∏d∈D,headTerm B d) ≤ (1815/1000:ℚ)*(1-(M-2*∑ d∈D,1/(d:ℚ)))) :
    (∏ p∈U,G p) ≤ 1815/1000 := by
  classical
  let H := U.filter (fun p => p+1∈D)
  let T := U.filter (fun p => p+1∉D)
  let E := T.image (fun p => p+1)
  have ih : H.image (fun p => p+1) ⊆ D := by
    intro d hd
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hd
    exact (mem_filter.mp hp).2
  have he : Disjoint D E := disjoint_left.mpr (by
    intro d hd he
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    exact (mem_filter.mp hp).2 hd)
  have hmass := even_mass (D∪E) A ha (by
    intro d hd
    rcases mem_union.mp hd with h|h
    · exact hs d h
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      obtain ⟨p5,pr,_,_,sup⟩ := hu p (mem_filter.mp hp).1
      exact ⟨by omega,(pr.odd_of_ne_two (by omega)).add_one.two_dvd,sup⟩)
  rw [sum_union he,show E=T.image (fun p => p+1) from rfl,
    sum_image (fun _ _ _ _ h => Nat.add_right_cancel h)] at hmass
  push_cast at hmass
  have subloss : (∑ p∈T,2/((p:ℚ)+1)) ≤ M-2*∑ d∈D,1/(d:ℚ) := by
    have h2 : (∑ p∈T,2/((p:ℚ)+1)) = 2*∑ p∈T,1/((p:ℚ)+1) := by
      rw [mul_sum]; apply sum_congr rfl; intro p _; ring
    rw [h2]
    linarith
  have head : (∏p∈H,G p)≤∏d∈D, headTerm B d := by
    apply le_trans _ (prod_le_prod_of_subset_of_one_le ih
      (fun d _ => (head_one B d).trans' (by norm_num)) (fun d _ _ => head_one B d))
    rw [prod_image (fun _ _ _ _ h => Nat.add_right_cancel h)]
    apply prod_le_prod (fun p h => g0 p (mem_filter.mp h).1)
    intro p hp
    obtain ⟨p5,pr,mod3,notB,_⟩ := hu p (mem_filter.mp hp).1
    simpa [headTerm, p5, pass pr, mod3, notB] using gc p (mem_filter.mp hp).1
  have tail := loss T (fun p hp => (hu p (mem_filter.mp hp).1).1)
  have tpos : 0≤∏p∈T,ordinary p := prod_nonneg (fun p hp =>
    (g0 p (mem_filter.mp hp).1).trans (go p (mem_filter.mp hp).1))
  have tail' : (1-(M-2*∑ d∈D,1/(d:ℚ)))*(∏p∈T,ordinary p)≤1 :=
    (mul_le_mul_of_nonneg_right (sub_le_sub_left subloss 1) tpos).trans tail
  have pH : 0≤(1815/1000:ℚ)*(1-(M-2*∑d∈D,1/(d:ℚ))) :=
    (prod_nonneg (fun p hp => g0 p (mem_filter.mp hp).1)).trans (head.trans cert)
  rw [←prod_filter_mul_prod_filter_not U (fun p => p+1∈D) G]
  apply (mul_le_mul (head.trans cert) (prod_le_prod (fun p hp => g0 p (mem_filter.mp hp).1)
    (fun p hp => go p (mem_filter.mp hp).1)) (prod_nonneg (fun p hp => g0 p (mem_filter.mp hp).1)) pH).trans
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left tail' (by norm_num : (0:ℚ)≤1815/1000)).trans_eq (mul_one _)

end SmallPrimeMass


namespace Equipo2SquareProduct
open Finset

theorem odd_square_tail (S : Finset ℕ) (odd : ∀ p ∈ S, Odd p) :
    ∀ N : ℕ, 3 ≤ N → (∀ p ∈ S, N ≤ p) →
    (∏ p ∈ S, (1+1/(p:ℚ)^2)) ≤ (2*((N:ℚ)-1))/(2*((N:ℚ)-1)-1) := by
  induction S using Finset.induction_on_min with
  | empty =>
    intro N hN _
    have h : (3:ℚ) ≤ N := by exact_mod_cast hN
    simp only [prod_empty]
    apply (le_div_iff₀ (by linarith)).mpr
    linarith
  | insert p S small ih =>
    intro N hN hNs
    have hNp := hNs p (mem_insert_self _ _)
    have np : (N:ℚ) ≤ p := by exact_mod_cast hNp
    have n : (3:ℚ) ≤ N := by exact_mod_cast hN
    have hp : (0:ℚ)<p := by linarith
    have denp : 0 < 2*((p:ℚ)-1)-1 := by linarith
    have denn : 0 < 2*((N:ℚ)-1)-1 := by linarith
    have denq : 0 < 2*((p:ℚ)+2-1)-1 := by linarith
    have oddS : ∀ t ∈ S, Odd t := fun t h => odd t (mem_insert_of_mem h)
    have space (t : ℕ) (ht : t ∈ S) : p+2 ≤ t := by
      have := small t ht
      have a := Nat.odd_iff.mp (odd p (mem_insert_self _ _))
      have b := Nat.odd_iff.mp (oddS t ht)
      omega
    have ht := ih oddS (p+2) (by omega) space
    push_cast at ht
    rw [prod_insert (fun h => (lt_irrefl p) (small p h))]
    calc
      _ ≤ (1+1/(p:ℚ)^2)*(2*((p:ℚ)+2-1)/(2*((p:ℚ)+2-1)-1)) :=
        mul_le_mul_of_nonneg_left ht (by positivity)
      _ ≤ (2*((p:ℚ)-1))/(2*((p:ℚ)-1)-1) := by
        rw [←mul_div_assoc,div_le_div_iff₀ denq denp]
        field_simp
        nlinarith
      _ ≤ (2*((N:ℚ)-1))/(2*((N:ℚ)-1)-1) := by
        apply (div_le_div_iff₀ denp denn).mpr
        nlinarith

private def squareTerm (p : ℕ) : ℚ :=
  if p.Prime ∧ 5≤p then 1+1/(p:ℚ)^2 else 1

private def squareBlock (i : ℕ) : ℚ := ∏j∈range 8,squareTerm (8*i+j)

private def boundBlock (i : ℕ) : ℚ :=
  ((([10612245,10142306,10081421,10022309,10007305,10015893,10003560,10005561,10004212,10003480,10001452,10001263,10002987,10001716,10000784,10000621,10000583,10001051,10000890,10000406,10000735,10000335,10000618,10000275,10000779,10000000,10000225,10000202,10000385,10000360,10000173,10000159] : List ℕ)[i]?.getD 0 : ℕ):ℚ)/10000000

private theorem combineBlocks (n : ℕ) :
    (∏p∈range (8*n),squareTerm p) = ∏i∈range n,squareBlock i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,prod_range_add,Finset.prod_range_succ (f:=squareBlock),ih]
    rfl

private theorem boundBlock_valid (i : Fin 32) : squareBlock i≤boundBlock i := by
  fin_cases i <;> decide +kernel

private theorem head_certificate :
    (∏ p ∈ (range 257).filter (fun p => p.Prime ∧ 5≤p), (1+1/(p:ℚ)^2)) *
      (512/511:ℚ) ≤ 1096/1000 := by
  have sub : (∏i∈range 32,squareBlock i) ≤ ∏i∈range 32,boundBlock i := by
    apply prod_le_prod
    · intro i _
      apply prod_nonneg
      intro j _
      unfold squareTerm
      split_ifs <;> positivity
    · intro i hi; exact boundBlock_valid ⟨i,mem_range.mp hi⟩
  rw [prod_filter]
  change (∏p∈range 257,squareTerm p)*(512/511:ℚ) ≤ _
  rw [prod_range_succ, show squareTerm 256=1 by decide +kernel,mul_one,
    show 256=8*32 by decide,combineBlocks]
  exact (mul_le_mul_of_nonneg_right sub (by norm_num : (0:ℚ)≤512/511)).trans (by decide +kernel)

theorem prime_square_product (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ 5≤p) :
    ∏ p ∈ P, (1+1/(p:ℚ)^2) ≤ 1096 / 1000 := by
  let w (p : ℕ) : ℚ := 1+1/(p:ℚ)^2
  change ∏ p ∈ P, w p ≤ _
  rw [← prod_filter_mul_prod_filter_not P (fun p => p<257) w]
  have head : P.filter (fun p => p<257) ⊆ (range 257).filter (fun p => p.Prime ∧ 5≤p) := by
    intro p hp
    obtain ⟨h,h'⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr h',hP _ h⟩
  have h := prod_le_prod_of_subset_of_one_le (f := w) head (fun _ _ => by unfold w; positivity)
    (fun p _ _ => by unfold w; exact le_add_of_nonneg_right (by positivity))
  have t := odd_square_tail (P.filter fun p => ¬p<257)
    (fun p hp => (hP p (mem_filter.mp hp).1).1.odd_of_ne_two (by have := (mem_filter.mp hp).2; omega))
    257 (by decide) (fun p hp => le_of_not_gt (mem_filter.mp hp).2)
  norm_num only [Nat.cast_ofNat, show 2*((257:ℚ)-1)=512 by norm_num,
    show (512:ℚ)-1=511 by norm_num] at t
  exact (mul_le_mul h t (prod_nonneg (fun p _ => by change 0 ≤ 1+1/(p:ℚ)^2; positivity))
    (prod_nonneg (fun p _ => by change 0 ≤ 1+1/(p:ℚ)^2; positivity))).trans head_certificate

end Equipo2SquareProduct
namespace Equipo2Forest
open Finset

theorem forest_product (P : Finset ℕ) (w G : ℕ → ℚ)
    (pos : ∀ p ∈ P, 0 < w p) (base : ∀ p ∈ P, w p ≤ G p)
    (unique : ∀ c ∈ P, ∀ r ∈ P, ∀ s ∈ P, c ∣ r+1 → c ∣ s+1 → r=s)
    (step : ∀ c ∈ P, ∀ r ∈ P, c ∣ r+1 → w c * G r ≤ G c) :
    (∏ p ∈ P, w p) ≤ ∏ p ∈ P.filter (fun r => ∀ c ∈ P, ¬c ∣ r+1), G p := by
  classical
  let L := P.filter (fun r => ∀ c ∈ P, ¬c ∣ r+1)
  let A := P \ L
  have aP : A ⊆ P := sdiff_subset
  have lP : L ⊆ P := filter_subset _ _
  have next (r : ℕ) (hr : r ∈ A) : ∃ c ∈ P, c ∣ r+1 := by
    by_contra! h
    exact (mem_sdiff.mp hr).2 (mem_filter.mpr ⟨aP hr,h⟩)
  choose child cm cd using next
  let g (r : ℕ) := if hr : r ∈ A then child r hr else 0
  have gm (r : ℕ) (h : r ∈ A) : g r ∈ P := by simpa [g,h] using cm r h
  have gd (r : ℕ) (h : r ∈ A) : g r ∣ r+1 := by simpa [g,h] using cd r h
  have inj : Set.InjOn g (A : Set ℕ) := by
    intro r hr s hs eq
    apply unique (g r) (gm r hr) r (aP hr) s (aP hs) (gd r hr)
    simpa [eq] using gd s hs
  let I := A.image g
  have iP : I ⊆ P := by
    intro c hc
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hc
    exact gm _ hr
  have selected : (∏ c ∈ I, w c)*(∏ r ∈ A, G r) ≤ ∏ c ∈ I, G c := by
    dsimp only [I]
    rw [prod_image inj,prod_image inj,←prod_mul_distrib]
    apply prod_le_prod
    · intro r hr
      exact mul_nonneg (pos _ (gm _ hr)).le ((pos _ (aP hr)).trans_le (base _ (aP hr))).le
    · intro r hr
      exact step _ (gm _ hr) _ (aP hr) (gd _ hr)
  have rem : (∏ c ∈ P \ I, w c) ≤ ∏ c ∈ P \ I, G c :=
    prod_le_prod (fun c h => (pos _ (mem_sdiff.mp h).1).le) (fun c h => base _ (mem_sdiff.mp h).1)
  have all : (∏ c ∈ P, w c)*(∏ r ∈ A, G r) ≤ ∏ c ∈ P, G c := by
    rw [←prod_sdiff iP,←prod_sdiff iP (f:=G),mul_assoc]
    exact mul_le_mul rem selected (mul_nonneg
      (prod_nonneg (fun i hi => (pos i (iP hi)).le))
      (prod_nonneg (fun i hi => ((pos i (aP hi)).trans_le (base i (aP hi))).le))) (by
      apply prod_nonneg; intro i hi
      exact ((pos i (mem_sdiff.mp hi).1).trans_le (base i (mem_sdiff.mp hi).1)).le)
  have gp : 0 < ∏ r ∈ A, G r := prod_pos (fun r hr => (pos _ (aP hr)).trans_le (base _ (aP hr)))
  rw [←prod_sdiff lP (f:=G),mul_comm (∏ r ∈ P \ L, G r)] at all
  exact le_of_mul_le_mul_right all gp

end Equipo2Forest
namespace AllSimpleCompensation
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul prod_primeFactors_pow_self)

theorem abundancy {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℚ)^n.factorization p) = 2 := by
  have hp (p : ℕ) (h : p ∈ n.primeFactors) : (p : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors h).ne_zero
  calc
    _ = ∏ p ∈ n.primeFactors, ((1 + (p:ℚ)^n.factorization p) / (p:ℚ)^n.factorization p) := by
      apply Finset.prod_congr rfl
      intro p h
      field_simp [hp p h]
      exact add_comm _ _
    _ = (∏ p ∈ n.primeFactors, (1 + (p:ℚ)^n.factorization p)) /
        (∏ p ∈ n.primeFactors, (p:ℚ)^n.factorization p) := Finset.prod_div_distrib _ _
    _ = (2*(n:ℚ))/n := by
      congr 1
      · exact_mod_cast prod_eq_two_mul hn
      · exact_mod_cast prod_primeFactors_pow_self hn.2.ne'
    _ = 2 := by field_simp [show (n:ℚ) ≠ 0 by exact_mod_cast hn.2.ne']


private theorem base_bound {p k b e : ℕ} (bp : 1≤b) (hp : b≤p) (he : k≤e) :
    1+1/(p:ℚ)^e ≤ 1+1/(b:ℚ)^k := by
  apply add_le_add_right
  apply one_div_le_one_div_of_le (pow_pos (by exact_mod_cast (by omega : 0<b)) _)
  exact_mod_cast (Nat.pow_le_pow_left hp k).trans (Nat.pow_le_pow_right (by omega : 0<p) he)

theorem impossible_relaxed {n : ℕ} {E P : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (edef : E=n.primeFactors.filter (fun p => p≠2 ∧ p≠3 ∧ n.factorization p≠1))
    (pdef : P=n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1))
    (ha : 15≤n.factorization 2) (he : ¬3∣n ∨ 15≤n.factorization 3)
    (budget : ∏ p∈E∪P,(1+1/(p:ℚ)^2) ≤ 1096/1000)
    (potential : ∏ p∈P,((p:ℚ)*(p+1)/(p^2+1)) ≤
      (500/499)*(1815/1000)*(1000/999)^3) : False := by
  have em (p : ℕ) : p∈E ↔ p∈n.primeFactors ∧ p≠2 ∧ p≠3 ∧ n.factorization p≠1 := by simp [edef]
  have pm (p : ℕ) : p∈P ↔ p∈n.primeFactors ∧ p≠2 ∧ n.factorization p=1 := by simp [pdef]
  have large_mem {p : ℕ} (hp : p.Prime) (h : 15≤n.factorization p) : p∈n.primeFactors := by
    apply Nat.mem_primeFactors.mpr
    refine ⟨hp,?_,hn.2.ne'⟩
    by_contra no
    rw [Nat.factorization_eq_zero_of_not_dvd no] at h
    omega
  have pf2 := large_mem Nat.prime_two ha
  have e3 (hd : 3∣n) : 15≤n.factorization 3 := he.resolve_left (fun no => no hd)
  have ep : Disjoint E P := disjoint_left.mpr (fun p h k => ((em p).mp h).2.2.2 ((pm p).mp k).2.2)
  have two : 2∉E∪P := by simp [edef,pdef]
  have three : 3∉E∪P := by
    by_cases hd : 3∣n
    · have := e3 hd
      simp [edef,pdef]; omega
    · simp [edef,pdef,Nat.factorization_eq_zero_of_not_dvd hd]
  let D := if 3∣n then insert 3 (E∪P) else E∪P
  have parts : n.primeFactors=insert 2 D := by
    by_cases hd : 3∣n
    · have pf3 := large_mem Nat.prime_three (e3 hd)
      ext p
      simp only [D,if_pos hd,mem_insert,mem_union,em,pm]
      grind
    · have no : 3∉n.primeFactors := fun h => hd (Nat.dvd_of_mem_primeFactors h)
      ext p
      simp only [D,if_neg hd,mem_insert,mem_union,em,pm]
      grind
  let c (p : ℕ) : ℚ := 1+1/(p:ℚ)^n.factorization p
  let u (p : ℕ) : ℚ := 1+1/(p:ℚ)^2
  let w (p : ℕ) : ℚ := (p:ℚ)*(p+1)/(p^2+1)
  have up (p : ℕ) : 0 < u p := by unfold u; positivity
  have cp (p : ℕ) : 0 ≤ c p := by unfold c; positivity
  let c3 : ℚ := if 3∣n then c 3 else 1
  have c3pos : 0 ≤ c3 := by unfold c3; split <;> first | exact cp _ | norm_num
  have eq : c 2*(c3*((∏ p∈E,c p)*(∏ p∈P,(1+1/(p:ℚ)))))=2 := by
    have a := abundancy hn
    change ∏ p∈n.primeFactors,c p = _ at a
    have simple : (∏ p∈P,c p) = ∏ p∈P,(1+1/(p:ℚ)) := by
      apply prod_congr rfl
      intro p hp
      simp [c,((pm p).mp hp).2.2]
    by_cases hd : 3∣n
    · simpa only [parts,D,if_pos hd,prod_insert (by simp [two] : 2∉insert 3 (E∪P)),
        prod_insert three,prod_union ep,simple,c3] using a
    · simpa only [parts,D,if_neg hd,prod_insert two,prod_union ep,simple,c3,one_mul] using a
  have eb : (∏ p∈E,c p) ≤ ∏ p∈E,u p := by
    apply prod_le_prod (fun p _ => cp p)
    intro p hp
    obtain ⟨pf,_,_,ne⟩ := (em p).mp hp
    have pp := Nat.prime_of_mem_primeFactors pf
    have pos := pp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors pf)
    exact base_bound pp.one_le (le_refl _) (by omega)
  have split_prod : (∏ p∈P,(1+1/(p:ℚ))) = (∏ p∈P,u p)*(∏ p∈P,w p) := by
    rw [←prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    have nz : (p:ℚ)≠0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors ((pm p).mp hp).1).ne_zero
    have den : (p:ℚ)^2+1≠0 := by positivity
    unfold u w
    field_simp [nz,den]
  have mid := mul_le_mul_of_nonneg_right eb (prod_nonneg (fun p (_ : p∈P) => (by positivity : (0:ℚ)≤1+1/p)))
  conv_rhs at mid => rw [split_prod,←mul_assoc,←prod_union ep]
  have wp : 0 ≤ ∏ p∈P,w p := prod_nonneg (fun p _ => by unfold w; positivity)
  have bound := mid.trans (mul_le_mul budget potential wp (by norm_num))
  have b2 : c 2≤1+1/(2:ℚ)^15 := base_bound (by decide) (le_refl _) ha
  have b3 : c3≤1+1/(3:ℚ)^15 := by
    unfold c3
    split
    · exact base_bound (by decide) (le_refl _) (e3 (by assumption))
    · norm_num
  have whole := mul_le_mul b2 (mul_le_mul b3 bound
    (mul_nonneg (prod_nonneg (fun p _ => cp p)) (prod_nonneg (fun p _ => by positivity))) (by positivity))
    (mul_nonneg c3pos (mul_nonneg (prod_nonneg (fun p _ => cp p)) (prod_nonneg (fun p _ => by positivity)))) (by positivity)
  rw [eq] at whole
  norm_num at whole

end AllSimpleCompensation
namespace Equipo2External
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1
theorem unique_component {n p r s : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hp2 : p ≠ 2) (hep : n.factorization p = 1)
    (hr : r ∈ n.primeFactors) (hs : s ∈ n.primeFactors)
    (hdr : p ∣ 1+r^n.factorization r) (hds : p ∣ 1+s^n.factorization s) :
    r = s := by
  by_contra hne
  let f (q : ℕ) := 1 + q^n.factorization q
  have hf : ∏ q ∈ n.primeFactors, f q = 2*n := prod_eq_two_mul hn
  have hmem : r ∈ n.primeFactors.erase s := Finset.mem_erase.mpr ⟨hne,hr⟩
  rw [← Finset.mul_prod_erase _ _ hs, ← Finset.mul_prod_erase _ _ hmem] at hf
  have dd : p^2 ∣ 2*n := by
    rw [← hf, ← mul_assoc, pow_two]
    exact dvd_trans (Nat.mul_dvd_mul hds hdr) (dvd_mul_right _ _)
  have v := ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization
    (by have := hn.2; omega : 2*n ≠ 0)).mp dd
  rw [Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply, hep,
    Nat.prime_two.factorization, Finsupp.single_eq_of_ne hp2] at v
  omega

end Equipo2External
namespace DetailedPotential

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem sparse_potential :
    ∃ G : ℕ → ℚ,
    (∀ p : ℕ, p.Prime → 5 ≤ p →
      (p:ℚ)*(p+1)/((p:ℚ)^2+1) ≤ G p) ∧
    (∀ c r : ℕ, c.Prime → 5 ≤ c → r.Prime → 5 ≤ r → r%3=1 → c ∣ r+1 →
      ((c:ℚ)*(c+1)/((c:ℚ)^2+1)) * G r ≤ G c) ∧
    (∀ p : ℕ, G p ≤ ((p:ℚ)+1)/((p:ℚ)-1)) ∧
    G 7 ≤ 12134400/10000000 ∧
    G 13 ≤ 10835000/10000000 ∧
    G 19 ≤ 10933200/10000000 ∧
    G 37 ≤ 10414707/10000000 ∧
    G 43 ≤ 10271845/10000000 ∧
    G 67 ≤ 10174830/10000000 ∧
    G 73 ≤ 10148043/10000000 ∧
    G 103 ≤ 10119936/10000000 := by
  let w (p : ℕ) : ℚ := (p:ℚ)*(p+1)/((p:ℚ)^2+1)
  let ordinary (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)
  let caps (p : ℕ) : ℕ :=
    if p = 7 then 12134400 else
    if p = 13 then 10834285 else
    if p = 19 then 10932566 else
    if p = 37 then 10414707 else
    if p = 43 then 10271845 else
    if p = 67 then 10174830 else
    if p = 73 then 10148043 else
    if p = 103 then 10119936 else
    if p = 823 then 10023573 else
    if p = 1021 then 10012785 else
    if p = 1459 then 10012785 else
    if p = 2917 then 10005931 else
    0
  let cutoff (p : ℕ) : ℕ :=
    if p = 7 then 25 else
    if p = 13 then 168 else
    if p = 19 then 50 else
    if p = 37 then 137 else
    if p = 43 then 458 else
    if p = 67 then 731 else
    if p = 73 then 1566 else
    if p = 103 then 850 else
    if p = 823 then 1752 else
    if p = 1021 then 6674 else
    if p = 1459 then 3373 else
    if p = 2917 then 7991 else
    0
  let row (i : Fin 12) : ℕ := ([7,13,19,37,43,67,73,103,823,1021,1459,2917] : List ℕ)[i.val]?.getD 0
  let bound (p : ℕ) : ℚ := (caps p : ℚ)/10000000
  let G (p : ℕ) := if (∃ i, row i = p) then min (ordinary p) (bound p) else ordinary p
  have upper (p : ℕ) : G p ≤ ordinary p := by
    dsimp [G]; split_ifs <;> simp
  have ord_mono {p r : ℕ} (hp : 1 < p) (hr : p ≤ r) : ordinary r ≤ ordinary p := by
    have hp' : 1 < (p:ℚ) := by exact_mod_cast hp
    have hr' : (p:ℚ) ≤ r := by exact_mod_cast hr
    apply (div_le_div_iff₀ (by linarith : 0 < (r:ℚ)-1)
      (by linarith : 0 < (p:ℚ)-1)).mpr
    nlinarith
  have cert : ∀ i : Fin 12, let c := row i
      2 ≤ cutoff c ∧ cutoff c < 22*c ∧ w c ≤ bound c ∧
      w c*ordinary (cutoff c) ≤ bound c ∧
      ∀ k : Fin 11, let r := 2*c*k.val-1
        r < cutoff c → 5 ≤ r → r%3=1 → SmallPrimeMass.screened r → w c * G r ≤ bound c := by
    intro i
    fin_cases i <;> decide +kernel
  have plain {c : ℕ} (hc : 5 ≤ c) : w c ≤ ordinary c := by
    have h : (5:ℚ) ≤ c := by exact_mod_cast hc
    apply (div_le_div_iff₀ (by positivity : (0:ℚ)<(c:ℚ)^2+1) (by linarith : 0 < (c:ℚ)-1)).mpr
    nlinarith [sq_nonneg (c:ℚ)]
  have base (p : ℕ) (hp : 5 ≤ p) : w p ≤ G p := by
    dsimp [G]
    split_ifs with h
    · obtain ⟨i,rfl⟩ := h
      exact le_min (plain hp) (cert i).2.2.1
    · exact plain hp
  have step (c r : ℕ) (pc : c.Prime) (hc : 5 ≤ c) (pr : r.Prime) (hr : 5 ≤ r) (r3 : r%3=1)
      (hd : c ∣ r+1) : w c * G r ≤ G c := by
    have cop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two pc).mpr (by omega)
    have two : 2 ∣ r+1 := (pr.odd_of_ne_two (by omega)).add_one.two_dvd
    obtain ⟨k,hk⟩ := cop.mul_dvd_of_dvd_of_dvd two hd
    have kpos : 0 < k := by
      by_contra! no
      have hz : k=0 := by omega
      simp [hz] at hk
    have grow : 2*c ≤ r+1 := by nlinarith only [hk,Nat.mul_le_mul_left (2*c) kpos]
    have wpos : 0 ≤ w c := by dsimp [w]; positivity
    have weak : w c * G r ≤ ordinary c := by
      have cg : (5:ℚ) ≤ c := by exact_mod_cast hc
      have rg : 2*(c:ℚ) ≤ r+1 := by exact_mod_cast grow
      have rr : (5:ℚ) ≤ r := by exact_mod_cast hr
      apply (mul_le_mul_of_nonneg_left (upper r) wpos).trans
      dsimp [w,ordinary]
      rw [div_mul_div_comm]
      apply (div_le_div_iff₀ (by exact mul_pos (by positivity) (by linarith) : 0 < ((c:ℚ)^2+1)*((r:ℚ)-1))
        (by linarith : 0 < (c:ℚ)-1)).mpr
      have hrg : 0 ≤ (r:ℚ)+1-2*c := by linarith
      have hfactor : 0 ≤ ((c:ℚ)+1)*((c:ℚ)+1)*((r:ℚ)+1-2*c) := by positivity
      nlinarith only [hfactor,cg,sq_nonneg ((c:ℚ)-1)]
    change w c * G r ≤ (if (∃ i, row i = c) then min (ordinary c) (bound c) else ordinary c)
    split_ifs with h
    · apply le_min weak
      obtain ⟨i,rfl⟩ := h
      by_cases far : cutoff (row i) ≤ r
      · exact ((mul_le_mul_of_nonneg_left (upper r) wpos).trans
          (mul_le_mul_of_nonneg_left (ord_mono (by have := (cert i).1; omega) far) wpos)).trans (cert i).2.2.2.1
      · have tiny : k < 11 := by
          by_contra! big
          have := Nat.mul_le_mul_left (2*row i) big
          have := (cert i).2.1
          omega
        have eq : 2*row i*k-1=r := by omega
        have near := (cert i).2.2.2.2 ⟨k,tiny⟩
        dsimp only at near
        rw [eq] at near
        exact near (by omega) hr r3 (SmallPrimeMass.pass pr)
    · exact weak
  refine ⟨G,fun p _ hp => base p hp,step,upper,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩ <;> decide +kernel

end DetailedPotential


namespace SmallPrimeMass
open Finset

private def core : Finset ℕ := {2,5,17,29,137,653,1361,18257,354689}

private def Sample (B : Finset ℕ) (M : ℚ) : Prop :=
  ∃ D : Finset ℕ, (∀ d∈D, 0<d ∧ 2∣d ∧ d.primeFactors⊆B) ∧
    (∏d∈D,headTerm B d) ≤ (1815/1000:ℚ)*(1-(M-2*∑d∈D,1/(d:ℚ)))

private theorem euler_anti {p t : ℕ} (ht : 2≤t) (hp : t≤p) : euler p≤euler t := by
  have a : (2:ℚ)≤t := by exact_mod_cast ht
  have b : (t:ℚ)≤p := by exact_mod_cast hp
  apply (div_le_div_iff₀ (by linarith : 0<(p:ℚ)-1) (by linarith : 0<(t:ℚ)-1)).mpr
  nlinarith

theorem from_sample {B A U : Finset ℕ} {M : ℚ} {G : ℕ → ℚ} (h : Sample B M)
    (sub : B⊆A) (ha : ∀ r∈A,2≤r)
    (hu : ∀ p∈U, 5≤p ∧ p.Prime ∧ p%3=1 ∧ p∉A ∧ (p+1).primeFactors⊆A)
    (g0 : ∀ p∈U, 0≤G p) (gc : ∀ p∈U, G p≤cap p)
    (go : ∀ p∈U, G p≤ordinary p) (hm : (∏r∈A,euler r)≤M) :
    (∏p∈U,G p) ≤ 1815/1000 := by
  obtain ⟨D,hs,hn⟩ := h
  exact certify U A B D G M ha (fun d hd => ⟨(hs d hd).1,(hs d hd).2.1,((hs d hd).2.2).trans sub⟩)
    (fun p hp => ⟨(hu p hp).1,(hu p hp).2.1,(hu p hp).2.2.1,
      (fun hb => (hu p hp).2.2.2.1 (sub hb)),(hu p hp).2.2.2.2⟩) g0 gc go hm hn

private theorem fast_sample (B D : Finset ℕ) (M : ℚ) (pr : ∀r∈B,r.Prime)
    (valid : ∀d∈D, 0<d ∧ d%2=0 ∧ ((∏r∈B,r)^16)%d=0)
    (value : (∏d∈D,headTerm B d) ≤ (1815/1000:ℚ)*(1-(M-2*∑d∈D,1/(d:ℚ)))) :
    Sample B M := by
  refine ⟨D,?_,value⟩
  intro d hd
  obtain ⟨dp,ev,hv⟩ := valid d hd
  refine ⟨dp,Nat.dvd_of_mod_eq_zero ev,?_⟩
  intro q hq
  have qp := Nat.prime_of_mem_primeFactors hq
  have dv := qp.dvd_of_dvd_pow ((Nat.dvd_of_mem_primeFactors hq).trans (Nat.dvd_of_mod_eq_zero hv))
  obtain ⟨r,hr,dr⟩ := (qp.prime.dvd_finsetProd_iff _).mp dv
  simpa [(Nat.prime_dvd_prime_iff_eq qp (pr r hr)).mp dr] using hr



private def ratio (p : ℕ) : ℕ × ℕ :=
  if p=7 then (12134400,10000000) else
  if p=13 then (10835000,10000000) else
  if p=19 then (10933200,10000000) else
  if p=37 then (10414707,10000000) else
  if p=43 then (10271845,10000000) else
  if p=67 then (10174830,10000000) else
  if p=73 then (10148043,10000000) else
  if p=103 then (10119936,10000000) else (p+1,p-1)

private def localRatio (B : Finset ℕ) (d : ℕ) : ℕ × ℕ :=
  let p := d-1
  if 5≤p ∧ screened p ∧ p%3=1 ∧ p∉B then ratio p else (1,1)

private theorem ratio_spec (B : Finset ℕ) (d : ℕ) :
    0<(localRatio B d).2 ∧
    headTerm B d = (((localRatio B d).1:ℕ):ℚ) / (((localRatio B d).2:ℕ):ℚ) := by
  dsimp only [localRatio,headTerm]
  split_ifs with h
  · have p5 := h.1
    unfold cap ratio
    split_ifs <;> try norm_num
    constructor
    · omega
    · unfold ordinary
      simp only [Nat.cast_sub (by omega : 1≤d-1), Nat.cast_one]
  · norm_num

private def accumulate (B : Finset ℕ) (M lo s h : ℕ) : Prop :=
  ∃ D : Finset ℕ, (∀ d∈D, d≤lo ∧ 0<d ∧ d%2=0 ∧ M%d=0) ∧
    (s:ℚ)/100000000 ≤ ∑d∈D,1/(d:ℚ) ∧ (∏d∈D,headTerm B d) ≤ (h:ℚ)/100000000

private def verifyRows (B : Finset ℕ) (M goalS goalH : ℕ) :
    ℕ → ℕ → ℕ → List (ℕ × ℕ × ℕ) → Bool
  | _,s,h,[] => decide (goalS ≤ s ∧ h≤goalH)
  | lo,s,h,(d,u,v)::rows =>
    decide (lo<d ∧ d%2=0 ∧ M%d=0 ∧ u*d ≤ s*d+100000000 ∧
      h*(localRatio B d).1 ≤ v*(localRatio B d).2) &&
      verifyRows B M goalS goalH d u v rows

private theorem verified {B : Finset ℕ} {M goalS goalH : ℕ} (rows : List (ℕ×ℕ×ℕ))
    (lo s h : ℕ) (acc : accumulate B M lo s h) (ok : verifyRows B M goalS goalH lo s h rows=true) :
    ∃ last, accumulate B M last goalS goalH := by
  induction rows generalizing lo s h with
  | nil =>
    obtain ⟨D,mem,sm,hd⟩ := acc
    have z : goalS ≤ s ∧ h≤goalH := of_decide_eq_true ok
    exact ⟨lo,D,mem,(div_le_div_of_nonneg_right (by exact_mod_cast z.1) (by norm_num)).trans sm,
      hd.trans (div_le_div_of_nonneg_right (by exact_mod_cast z.2) (by norm_num))⟩
  | cons line rows ih =>
    obtain ⟨d,u,v⟩ := line
    obtain ⟨D,mem,sm,hd⟩ := acc
    obtain ⟨step,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨inc,even,divi,sumB,prodB⟩ := of_decide_eq_true step
    apply ih d u v _ rest
    have nd : d∉D := fun hd' => (not_le_of_gt inc) (mem d hd').1
    have dp : (0:ℚ)<d := by exact_mod_cast (show 0<d by omega)
    refine ⟨insert d D,?_,?_,?_⟩
    · intro y hy
      rcases mem_insert.mp hy with rfl|old
      · exact ⟨le_rfl,by omega,even,divi⟩
      · exact ⟨(mem y old).1.trans inc.le,(mem y old).2⟩
    · rw [sum_insert nd]
      apply le_trans _ (add_le_add (le_refl (1/(d:ℚ))) sm)
      have q : (u:ℚ)*d≤(s:ℚ)*d+100000000 := by exact_mod_cast sumB
      field_simp
      linarith
    · rw [prod_insert nd]
      apply (mul_le_mul_of_nonneg_left hd ((head_one B d).trans' (by norm_num))).trans
      obtain ⟨pos,rep⟩ := ratio_spec B d
      rw [rep]
      have den : (0:ℚ)<(localRatio B d).2 := by exact_mod_cast pos
      have q : (h:ℚ)*(localRatio B d).1≤(v:ℚ)*(localRatio B d).2 := by exact_mod_cast prodB
      field_simp
      linarith

private theorem reflected (B : Finset ℕ) (M goalS goalH : ℕ) (bound : ℚ)
    (rows : List (ℕ×ℕ×ℕ)) (pr : ∀ r∈B,r.Prime)
    (factor : M ∣ (∏r∈B,r)^16)
    (ok : verifyRows B M goalS goalH 0 0 100000000 rows=true)
    (numeric : (goalH:ℚ)/100000000 ≤ (1815/1000:ℚ)*(1-(bound-2*((goalS:ℚ)/100000000)))) :
    Sample B bound := by
  have start : accumulate B M 0 0 100000000 := ⟨∅,by simp,by norm_num,by norm_num⟩
  obtain ⟨last,D,valid,sm,hd⟩ := verified rows 0 0 100000000 start ok
  apply fast_sample B D bound pr (fun d hm => ⟨(valid d hm).2.1,(valid d hm).2.2.1,
    Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero (valid d hm).2.2.2).trans factor)⟩)
  linarith

private theorem core_prime : ∀r∈core,r.Prime := by
  intro r hr
  simp [core] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num



set_option maxRecDepth 4000 in
private theorem sample_base : Sample core ((∏r∈core,euler r)*euler 53^2) := by
  apply reflected core 75757507501130240000 137702990 156484438 _ [(2,50000000,100000000),(4,75000000,100000000),(8,87500000,121344000),(10,97500000,121344000),(16,103750000,121344000),(20,108750000,132667823),(32,111875000,141512345),(34,114816176,141512345),(40,117316176,141512345),(50,119316176,141512345),(58,121040313,141512345),(64,122602813,141512345),(68,124073401,143986406),(80,125323401,147678366),(100,126323401,147678366),(116,127185469,147678366),(128,127966719,150022468),(136,128702013,150022468),(160,129327013,150022468),(170,129915248,150022468),(200,130415248,151537847),(232,130846282,151537847),(250,131246282,151537847),(256,131636907,151537847),(272,132004554,152660350),(274,132369517,152660350),(290,132714344,152660350),(320,133026844,152660350),(340,133320961,152660350),(400,133570961,152660350),(464,133786478,153321218),(500,133986478,153936966),(512,134181790,153936966),(544,134365613,153936966),(548,134548094,154500838),(578,134721104,155037300),(580,134893517,155037300),(640,135049767,155037300),(680,135196825,155037300),(800,135321825,155037300),(850,135439472,155037300),(928,135547230,155037300),(986,135648649,155037300),(1000,135748649,155037300),(1024,135846305,155037300),(1088,135938216,155322820),(1096,136029456,155322820),(1156,136115961,155322820),(1160,136202167,155322820),(1250,136282167,155571735),(1280,136360292,155815197),(1306,136436861,155815197),(1360,136510390,155815197),(1370,136583382,155815197),(1450,136652347,155815197),(1600,136714847,155815197),(1682,136774300,155815197),(1700,136833123,155998725),(1856,136887002,155998725),(1972,136937711,155998725),(2000,136987711,156154880),(2048,137036539,156154880),(2176,137082494,156154880),(2192,137128114,156154880),(2312,137171366,156290080),(2320,137214469,156290080),(2500,137254469,156290080),(2560,137293531,156290080),(2612,137331815,156290080),(2720,137368579,156405084),(2722,137405316,156405084),(2740,137441812,156405084),(2890,137476414,156405084),(2900,137510896,156405084),(3200,137542146,156405084),(3364,137571872,156405084),(3400,137601283,156405084),(3712,137628222,156405084),(3944,137653576,156484438),(4000,137678576,156484438),(4096,137702990,156484438)] core_prime
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4000 in
private theorem sample_7 : Sample (insert 7 core) ((∏r∈(insert 7 core),euler r)*euler 23) := by
  apply reflected (insert 7 core) 1818937755102137062400000 160608411 148930670 _ [(2,50000000,100000000),(4,75000000,100000000),(8,87500000,100000000),(10,97500000,100000000),(14,104642857,108350000),(16,110892857,108350000),(20,115892857,118461222),(28,119464285,118461222),(32,122589285,126358637),(34,125530461,126358637),(40,128030461,126358637),(50,130030461,126358637),(56,131816175,126358637),(58,133540312,126358637),(64,135102812,126358637),(68,136573400,128567766),(70,138001971,128567766),(80,139251971,131864376),(98,140272379,134611551),(100,141272379,134611551),(112,142165236,134611551),(116,143027304,134611551),(128,143808554,136748243),(136,144543848,136748243),(140,145258133,138730102),(160,145883133,138730102),(170,146471368,138730102),(196,146981572,138730102),(200,147481572,140131417),(224,147928000,141393863),(232,148359034,141393863),(238,148779202,141393863),(250,149179202,141393863),(256,149569827,141393863),(272,149937474,142441225),(274,150302437,142441225),(280,150659579,142441225),(290,151004406,142441225),(320,151316906,142441225),(340,151611023,142441225),(350,151896737,143259853),(392,152151839,143259853),(400,152401839,143259853),(406,152648144,143259853),(448,152871358,143259853),(464,153086875,143880026),(476,153296959,143880026),(490,153501040,143880026),(500,153701040,144457858),(512,153896352,144457858),(544,154080175,144457858),(548,154262656,144987008),(560,154441227,144987008),(578,154614237,145490436),(580,154786650,145490436),(640,154942900,145490436),(680,155089958,145490436),(686,155235730,145490436),(700,155378587,145490436),(784,155506138,145490436),(800,155631138,145490436),(812,155754290,145849672),(850,155871937,145849672),(896,155983544,145849672),(928,156091302,145849672),(952,156196344,145849672),(980,156298384,145849672),(986,156399803,145849672),(1000,156499803,145849672),(1024,156597459,145849672),(1088,156689370,146118272),(1096,156780610,146118272),(1120,156869895,146118272),(1156,156956400,146118272),(1160,157042606,146118272),(1190,157126639,146118272),(1250,157206639,146352436),(1280,157284764,146581470),(1306,157361333,146581470),(1360,157434862,146581470),(1370,157507854,146581470),(1372,157580740,146581470),(1400,157652168,146791172),(1450,157721133,146791172),(1568,157784908,146978645),(1600,157847408,146978645),(1624,157908984,146978645),(1666,157969008,146978645),(1682,158028461,146978645),(1700,158087284,147151765),(1750,158144426,147151765),(1792,158200229,147151765),(1856,158254108,147151765),(1904,158306629,147151765),(1918,158358766,147151765),(1960,158409786,147151765),(1972,158460495,147151765),(2000,158510495,147299065),(2030,158559756,147444331),(2048,158608584,147444331),(2176,158654539,147444331),(2192,158700159,147444331),(2240,158744801,147576096),(2312,158788053,147703868),(2320,158831156,147703868),(2380,158873172,147703868),(2450,158913988,147703868),(2500,158953988,147703868),(2560,158993050,147703868),(2612,159031334,147703868),(2720,159068098,147812554),(2722,159104835,147812554),(2740,159141331,147812554),(2744,159177774,147812554),(2800,159213488,147812554),(2842,159248674,147812554),(2890,159283276,147812554),(2900,159317758,147812554),(3136,159349645,147812554),(3200,159380895,147812554),(3248,159411683,147812554),(3332,159441695,147901331),(3364,159471421,147901331),(3400,159500832,147901331),(3430,159529986,147901331),(3500,159558557,147985895),(3584,159586458,148068523),(3712,159613397,148068523),(3808,159639657,148068523),(3836,159665725,148068523),(3920,159691235,148144107),(3944,159716589,148219269),(4000,159741589,148219269),(4046,159766304,148219269),(4060,159790934,148219269),(4096,159815348,148219269),(4250,159838877,148219269),(4352,159861854,148219269),(4384,159884664,148219269),(4480,159906985,148219269),(4624,159928611,148219269),(4640,159950162,148283185),(4658,159971630,148346881),(4760,159992638,148409238),(4802,160013462,148471076),(4900,160033870,148471076),(4930,160054153,148471076),(5000,160074153,148530489),(5120,160093684,148588532),(5224,160112826,148588532),(5440,160131208,148588532),(5444,160149576,148643141),(5480,160167824,148697411),(5488,160186045,148697411),(5600,160203902,148697411),(5684,160221495,148749751),(5780,160238796,148801240),(5800,160256037,148801240),(5950,160272843,148801240),(6250,160288843,148801240),(6272,160304786,148848705),(6400,160320411,148848705),(6496,160335805,148848705),(6530,160351118,148894309),(6664,160366124,148894309),(6728,160380987,148894309),(6800,160395692,148894309),(6850,160410290,148894309),(6860,160424867,148894309),(6902,160439355,148894309),(7000,160453640,148894309),(7168,160467590,148894309),(7250,160481383,148894309),(7424,160494852,148894309),(7616,160507982,148894309),(7672,160521016,148894309),(7840,160533771,148894309),(7888,160546448,148894309),(7946,160559032,148894309),(8000,160571532,148894309),(8092,160583889,148894309),(8120,160596204,148894309),(8192,160608411,148930670)] (fun r hr => (mem_insert.mp hr).elim (fun eq => eq ▸ (by norm_num : Nat.Prime 7)) (fun hr => core_prime r hr))
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4000 in
private theorem sample_7_11 : Sample (insert 11 (insert 7 core)) ((∏r∈(insert 11 (insert 7 core)),euler r)) := by
  apply reflected (insert 11 (insert 7 core)) 1155093252688981760000 172840614 159487373 _ [(2,50000000,100000000),(4,75000000,100000000),(8,87500000,100000000),(10,97500000,100000000),(14,104642857,108350000),(16,110892857,108350000),(20,115892857,118461222),(22,120438311,118461222),(28,124009739,118461222),(32,127134739,126358637),(34,130075915,126358637),(40,132575915,126358637),(44,134848642,129793634),(50,136848642,129793634),(56,138634356,129793634),(58,140358493,129793634),(64,141920993,129793634),(68,143391581,132062817),(70,144820152,132062817),(80,146070152,135449044),(88,147206515,135449044),(98,148226923,138270900),(100,149226923,138270900),(110,150136013,140831473),(112,151028870,140831473),(116,151890938,140831473),(128,152672188,143066894),(136,153407482,143066894),(140,154121767,145140328),(154,154771117,145140328),(160,155396117,145140328),(170,155984352,145140328),(176,156552533,145140328),(196,157062737,145140328),(200,157562737,146606392),(220,158017282,146606392),(224,158463710,147927171),(232,158894744,147927171),(238,159314912,147927171),(242,159728135,149159898),(250,160128135,149159898),(256,160518760,149159898),(272,160886407,150264787),(274,161251370,150264787),(280,161608512,150264787),(290,161953339,150264787),(308,162278014,151246910),(320,162590514,151246910),(340,162884631,151246910),(350,163170345,152116146),(352,163454435,152116146),(374,163721814,152933975),(392,163976916,152933975),(400,164226916,152933975),(406,164473221,152933975),(440,164700493,153632304),(448,164923707,153632304),(464,165139224,154297379),(476,165349308,154297379),(484,165555919,154297379),(490,165760000,154297379),(500,165960000,154917048),(512,166155312,154917048),(544,166339135,154917048),(548,166521616,155484510),(550,166703434,155484510),(560,166882005,155484510),(578,167055015,156024387),(580,167227428,156024387),(616,167389765,156024387),(638,167546504,156024387),(640,167702754,156024387),(680,167849812,156024387),(686,167995584,156024387),(700,168138441,156024387),(704,168280486,156024387),(748,168414175,156024387),(770,168544045,156430701),(784,168671596,156430701),(800,168796596,156430701),(812,168919748,156816950),(850,169037395,156816950),(880,169151031,156816950),(896,169262638,156816950),(928,169370396,156816950),(952,169475438,156816950),(968,169578743,157141623),(980,169680783,157141623),(986,169782202,157141623),(1000,169882202,157141623),(1024,169979858,157141623),(1078,170072622,157141623),(1088,170164533,157431019),(1096,170255773,157431019),(1100,170346682,157431019),(1120,170435967,157431019),(1156,170522472,157431019),(1160,170608678,157431019),(1190,170692711,157431019),(1210,170775355,157431019),(1232,170856523,157687005),(1250,170936523,157939709),(1276,171014892,157939709),(1280,171093017,158186876),(1306,171169586,158186876),(1360,171243115,158186876),(1370,171316107,158186876),(1372,171388993,158186876),(1400,171460421,158413181),(1408,171531443,158413181),(1450,171600408,158413181),(1496,171667252,158413181),(1540,171732187,158413181),(1568,171795962,158615497),(1600,171858462,158615497),(1624,171920038,158615497),(1666,171980062,158615497),(1682,172039515,158615497),(1694,172098546,158802986),(1700,172157369,158990034),(1750,172214511,158990034),(1760,172271329,159170911),(1792,172327132,159170911),(1856,172381011,159170911),(1870,172434486,159170911),(1904,172487007,159170911),(1918,172539144,159170911),(1936,172590796,159170911),(1960,172641816,159170911),(1972,172692525,159170911),(2000,172742525,159330242),(2030,172791786,159487373),(2048,172840614,159487373)] (fun r hr => (mem_insert.mp hr).elim (fun eq => eq ▸ (by norm_num : Nat.Prime 11)) (fun hr => (fun r hr => (mem_insert.mp hr).elim (fun eq => eq ▸ (by norm_num : Nat.Prime 7)) (fun hr => core_prime r hr)) r hr))
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4000 in
private theorem sample_7_13 : Sample (insert 13 (insert 7 core)) ((∏r∈(insert 13 (insert 7 core)),euler r)) := by
  apply reflected (insert 13 (insert 7 core)) 35795649344000 163848393 137235454 _ [(2,50000000,100000000),(4,75000000,100000000),(8,87500000,100000000),(10,97500000,100000000),(14,104642857,100000000),(16,110892857,100000000),(20,115892857,109332000),(26,119739010,109332000),(28,123310438,109332000),(32,126435438,116620800),(34,129376614,116620800),(40,131876614,116620800),(50,133876614,116620800),(52,135799690,116620800),(56,137585404,116620800),(58,139309541,116620800),(64,140872041,116620800),(68,142342629,118659682),(70,143771200,118659682),(80,145021200,121702238),(98,146041608,124237702),(100,147041608,124237702),(104,148003146,125727760),(112,148896003,125727760),(116,149758071,125727760),(128,150539321,127723439),(130,151308551,127723439),(136,152043845,127723439),(140,152758130,129574504),(160,153383130,129574504),(170,153971365,129574504),(182,154520815,131014221),(196,155031019,131014221),(200,155531019,132337597),(208,156011788,132337597),(224,156458216,133529828),(232,156889250,133529828),(238,157309418,133529828),(250,157709418,133529828),(256,158100043,133529828),(260,158484658,133529828),(272,158852305,134518938),(274,159217268,134518938),(280,159574410,134518938),(290,159919237,134518938),(320,160231737,134518938),(338,160527594,135319646),(340,160821711,135319646),(350,161107425,136097346),(364,161382150,136097346),(392,161637252,136097346),(400,161887252,136097346),(406,162133557,136097346),(416,162373941,136097346),(442,162600185,136097346),(448,162823399,136097346),(464,163038916,136686512),(476,163249000,136686512),(490,163453081,136686512),(500,163653081,137235454),(512,163848393,137235454)] (fun r hr => (mem_insert.mp hr).elim (fun eq => eq ▸ (by norm_num : Nat.Prime 13)) (fun hr => (fun r hr => (mem_insert.mp hr).elim (fun eq => eq ▸ (by norm_num : Nat.Prime 7)) (fun hr => core_prime r hr)) r hr))
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4000 in
private theorem sample_7_19 : Sample (insert 19 (insert 7 core)) ((∏r∈(insert 19 (insert 7 core)),euler r)) := by
  apply reflected (insert 19 (insert 7 core)) 4024362944000 159995971 140179680 _ [(2,50000000,100000000),(4,75000000,100000000),(8,87500000,100000000),(10,97500000,100000000),(14,104642857,108350000),(16,110892857,108350000),(20,115892857,108350000),(28,119464285,108350000),(32,122589285,115573334),(34,125530461,115573334),(38,128162039,120366242),(40,130662039,120366242),(50,132662039,120366242),(56,134447753,120366242),(58,136171890,120366242),(64,137734390,120366242),(68,139204978,122470606),(70,140633549,122470606),(76,141949338,122470606),(80,143199338,125610878),(98,144219746,128227772),(100,145219746,128227772),(112,146112603,128227772),(116,146974671,128227772),(128,147755921,130263134),(136,148491215,130263134),(140,149205500,132151006),(152,149863394,133913020),(160,150488394,133913020),(170,151076629,133913020),(190,151602944,133913020),(196,152113148,133913020),(200,152613148,135265677),(224,153059576,136484287),(232,153490610,136484287),(238,153910778,136484287),(250,154310778,136484287),(256,154701403,136484287),(266,155077342,136484287),(272,155444989,137495282),(274,155809952,137495282),(280,156167094,137495282),(290,156511921,137495282),(304,156840868,137495282),(320,157153368,137495282),(340,157447485,137495282),(350,157733199,138285485),(380,157996356,139017155),(392,158251458,139017155),(400,158501458,139017155),(406,158747763,139017155),(448,158970977,139017155),(464,159186494,139618961),(476,159396578,139618961),(490,159600659,139618961),(500,159800659,140179680),(512,159995971,140179680)] (fun r hr => (mem_insert.mp hr).elim (fun eq => eq ▸ (by norm_num : Nat.Prime 19)) (fun hr => (fun r hr => (mem_insert.mp hr).elim (fun eq => eq ▸ (by norm_num : Nat.Prime 7)) (fun hr => core_prime r hr)) r hr))
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4000 in
private theorem sample_11 : Sample (insert 11 core) ((∏r∈(insert 11 core),euler r)*euler 67) := by
  apply reflected (insert 11 core) 1008332424840043494400000 151533967 168317050 _ [(2,50000000,100000000),(4,75000000,100000000),(8,87500000,121344000),(10,97500000,121344000),(16,103750000,121344000),(20,108750000,132667823),(22,113295454,132667823),(32,116420454,141512345),(34,119361630,141512345),(40,121861630,141512345),(44,124134357,145359288),(50,126134357,145359288),(58,127858494,145359288),(64,129420994,145359288),(68,130891582,147900605),(80,132141582,151692929),(88,133277945,151692929),(100,134277945,151692929),(110,135187035,154502058),(116,136049103,154502058),(128,136830353,156954472),(136,137565647,156954472),(160,138190647,156954472),(170,138778882,156954472),(176,139347063,156954472),(200,139847063,158539871),(220,140301608,158539871),(232,140732642,158539871),(242,141145865,159861037),(250,141545865,159861037),(256,141936490,159861037),(272,142304137,161045193),(274,142669100,161045193),(290,143013927,161045193),(320,143326427,161045193),(340,143620544,161045193),(352,143904634,161045193),(374,144172013,161911028),(400,144422013,161911028),(440,144649285,162650348),(464,144864802,163354463),(484,145071413,163354463),(500,145271413,164010506),(512,145466725,164010506),(544,145650548,164010506),(548,145833029,164611278),(550,146014847,164611278),(578,146187857,165182845),(580,146360270,165182845),(638,146517009,165182845),(640,146673259,165182845),(680,146820317,165182845),(704,146962362,165182845),(748,147096051,165182845),(800,147221051,165182845),(850,147338698,165182845),(880,147452334,165182845),(928,147560092,165182845),(968,147663397,165524839),(986,147764816,165524839),(1000,147864816,165524839),(1024,147962472,165524839),(1088,148054383,165829673),(1096,148145623,165829673),(1100,148236532,165829673),(1156,148323037,165829673),(1160,148409243,165829673),(1210,148491887,165829673),(1250,148571887,166095426),(1276,148650256,166095426),(1280,148728381,166355357),(1306,148804950,166355357),(1360,148878479,166355357),(1370,148951471,166355357),(1408,149022493,166355357),(1450,149091458,166355357),(1496,149158302,166355357),(1600,149220802,166355357),(1682,149280255,166355357),(1700,149339078,166551300),(1760,149395896,166740779),(1856,149449775,166740779),(1870,149503250,166740779),(1936,149554902,166740779),(1972,149605611,166740779),(2000,149655611,166907687),(2048,149704439,166907687),(2176,149750394,166907687),(2192,149796014,166907687),(2200,149841468,166907687),(2312,149884720,167052196),(2320,149927823,167052196),(2420,149969145,167052196),(2500,150009145,167052196),(2552,150048329,167183218),(2560,150087391,167183218),(2612,150125675,167183218),(2662,150163240,167183218),(2720,150200004,167306238),(2722,150236741,167306238),(2740,150273237,167306238),(2750,150309600,167428004),(2816,150345111,167428004),(2890,150379713,167428004),(2900,150414195,167428004),(2992,150447617,167428004),(3014,150480795,167428004),(3190,150512142,167428004),(3200,150543392,167428004),(3364,150573118,167428004),(3400,150602529,167428004),(3520,150630938,167428004),(3712,150657877,167428004),(3740,150684614,167517586),(3872,150710440,167517586),(3944,150735794,167602578),(4000,150760794,167602578),(4096,150785208,167602578),(4114,150809515,167602578),(4250,150833044,167602578),(4352,150856021,167602578),(4384,150878831,167602578),(4400,150901558,167602578),(4624,150923184,167602578),(4640,150944735,167674852),(4658,150966203,167746878),(4840,150986864,167746878),(4930,151007147,167746878),(5000,151027147,167814004),(5104,151046739,167814004),(5120,151066270,167879582),(5224,151085412,167879582),(5324,151104194,167942671),(5440,151122576,167942671),(5444,151140944,168004392),(5480,151159192,168065730),(5500,151177373,168065730),(5632,151195128,168065730),(5780,151212429,168123905),(5800,151229670,168123905),(5984,151246381,168123905),(6028,151262970,168123905),(6050,151279498,168123905),(6250,151295498,168123905),(6358,151311226,168123905),(6380,151326899,168176625),(6400,151342524,168176625),(6530,151357837,168228150),(6728,151372700,168228150),(6800,151387405,168228150),(6850,151402003,168228150),(7018,151416252,168228150),(7040,151430456,168275956),(7250,151444249,168275956),(7424,151457718,168275956),(7480,151471086,168275956),(7744,151483999,168275956),(7888,151496676,168275956),(7946,151509260,168275956),(8000,151521760,168275956),(8192,151533967,168317050)] (fun r hr => (mem_insert.mp hr).elim (fun eq => eq ▸ (by norm_num : Nat.Prime 11)) (fun hr => core_prime r hr))
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4000 in
private theorem sample_11_13 : Sample (insert 13 (insert 11 core)) ((∏r∈(insert 13 (insert 11 core)),euler r)) := by
  apply reflected (insert 13 (insert 11 core)) 2215306337373575557196800000 163549705 173585209 _ [(2,50000000,100000000),(4,75000000,100000000),(8,87500000,121344000),(10,97500000,121344000),(16,103750000,121344000),(20,108750000,132667823),(22,113295454,132667823),(26,117141607,132667823),(32,120266607,141512345),(34,123207783,141512345),(40,125707783,141512345),(44,127980510,145359288),(50,129980510,145359288),(52,131903586,145359288),(58,133627723,145359288),(64,135190223,145359288),(68,136660811,147900605),(80,137910811,151692929),(88,139047174,151692929),(100,140047174,151692929),(104,141008712,153512274),(110,141917802,156355094),(116,142779870,156355094),(128,143561120,158836921),(130,144330350,158836921),(136,145065644,158836921),(160,145690644,158836921),(170,146278879,158836921),(176,146847060,158836921),(200,147347060,160441335),(208,147827829,160441335),(220,148282374,160441335),(232,148713408,160441335),(242,149126631,161778347),(250,149526631,161778347),(256,149917256,161778347),(260,150301871,161778347),(272,150669518,162976706),(274,151034481,162976706),(286,151384131,162976706),(290,151728958,162976706),(320,152041458,162976706),(338,152337315,163946806),(340,152631432,163946806),(352,152915522,163946806),(374,153182901,164828241),(400,153432901,164828241),(416,153673285,164828241),(440,153900557,165580882),(442,154126801,165580882),(464,154342318,166297683),(484,154548929,166297683),(500,154748929,166965546),(512,154944241,166965546),(520,155136548,166965546),(544,155320371,166965546),(548,155502852,167577142),(550,155684670,167577142),(572,155859495,168165132),(578,156032505,168749039),(580,156204918,168749039),(638,156361657,168749039),(640,156517907,168749039),(650,156671753,168749039),(676,156819681,168749039),(680,156966739,168749039),(704,157108784,168749039),(748,157242473,168749039),(754,157375098,168749039),(800,157500098,168749039),(832,157620290,168749039),(850,157737937,168749039),(880,157851573,168749039),(884,157964695,169131690),(928,158072453,169131690),(968,158175758,169481860),(986,158277177,169481860),(1000,158377177,169481860),(1024,158474833,169481860),(1040,158570986,169808415),(1088,158662897,170121138),(1096,158754137,170121138),(1100,158845046,170121138),(1144,158932458,170121138),(1156,159018963,170121138),(1160,159105169,170121138),(1210,159187813,170121138),(1250,159267813,170393769),(1276,159346182,170393769),(1280,159424307,170660426),(1300,159501230,170660426),(1306,159577799,170660426),(1352,159651763,170660426),(1360,159725292,170660426),(1370,159798284,170660426),(1408,159869306,170660426),(1430,159939236,170899447),(1450,160008201,170899447),(1496,160075045,170899447),(1508,160141357,170899447),(1600,160203857,170899447),(1664,160263953,171105103),(1682,160323406,171105103),(1690,160382577,171105103),(1700,160441400,171306641),(1760,160498218,171501530),(1768,160554779,171501530),(1856,160608658,171501530),(1870,160662133,171501530),(1936,160713785,171501530),(1972,160764494,171501530),(2000,160814494,171673204),(2048,160863322,171673204),(2080,160911398,171673204),(2176,160957353,171673204),(2192,161002973,171673204),(2200,161048427,171673204),(2210,161093675,171673204),(2288,161137381,171823400),(2312,161180633,171972165),(2320,161223736,171972165),(2420,161265058,171972165),(2500,161305058,171972165),(2552,161344242,172107046),(2560,161383304,172107046),(2600,161421765,172107046),(2612,161460049,172107046),(2662,161497614,172107046),(2704,161534596,172107046),(2720,161571360,172233689),(2722,161608097,172233689),(2740,161644593,172233689),(2750,161680956,172359042),(2816,161716467,172359042),(2860,161751432,172359042),(2890,161786034,172359042),(2900,161820516,172359042),(2992,161853938,172359042),(3014,161887116,172359042),(3016,161920272,172359042),(3146,161952058,172359042),(3190,161983405,172359042),(3200,162014655,172359042),(3250,162045424,172359042),(3328,162075472,172359042),(3364,162105198,172359042),(3380,162134783,172359042),(3400,162164194,172359042),(3520,162192603,172359042),(3536,162220883,172359042),(3562,162248957,172359042),(3712,162275896,172359042),(3718,162302792,172359042),(3740,162329529,172451262),(3770,162356054,172542797),(3872,162381880,172542797),(3944,162407234,172630338),(4000,162432234,172630338),(4096,162456648,172630338),(4114,162480955,172630338),(4160,162504993,172713374),(4250,162528522,172713374),(4352,162551499,172713374),(4384,162574309,172713374),(4394,162597067,172713374),(4400,162619794,172713374),(4420,162642418,172713374),(4576,162664271,172713374),(4624,162685897,172713374),(4640,162707448,172787852),(4658,162728916,172862074),(4840,162749577,172862074),(4862,162770144,172933211),(4930,162790427,172933211),(5000,162810427,173002412),(5104,162830019,173002412),(5120,162849550,173070018),(5200,162868780,173070018),(5224,162887922,173070018),(5324,162906704,173135058),(5408,162925195,173199111),(5440,162943577,173199111),(5444,162961945,173262764),(5480,162980193,173326022),(5500,162998374,173326022),(5632,163016129,173326022),(5720,163033611,173326022),(5746,163051014,173326022),(5780,163068315,173386018),(5800,163085556,173386018),(5984,163102267,173386018),(6028,163118856,173386018),(6032,163135434,173386018),(6050,163151962,173386018),(6250,163167962,173386018),(6292,163183855,173386018),(6358,163199583,173386018),(6380,163215256,173440389),(6400,163230881,173440389),(6500,163246265,173440389),(6530,163261578,173493527),(6656,163276602,173493527),(6728,163291465,173493527),(6760,163306257,173493527),(6800,163320962,173493527),(6850,163335560,173493527),(7018,163349809,173493527),(7040,163364013,173542829),(7072,163378153,173542829),(7124,163392190,173542829),(7150,163406176,173542829),(7250,163419969,173542829),(7424,163433438,173542829),(7436,163446886,173542829),(7480,163460254,173542829),(7514,163473562,173542829),(7540,163486824,173542829),(7744,163499737,173542829),(7888,163512414,173542829),(7946,163524998,173542829),(8000,163537498,173542829),(8192,163549705,173585209)] (fun r hr => (mem_insert.mp hr).elim (fun eq => eq ▸ (by norm_num : Nat.Prime 13)) (fun hr => (fun r hr => (mem_insert.mp hr).elim (fun eq => eq ▸ (by norm_num : Nat.Prime 11)) (fun hr => core_prime r hr)) r hr))
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4000 in
private theorem sample_11_19 : Sample (insert 19 (insert 11 core)) ((∏r∈(insert 19 (insert 11 core)),euler r)) := by
  apply reflected (insert 19 (insert 11 core)) 1215710391314059520000 156979445 162751121 _ [(2,50000000,100000000),(4,75000000,100000000),(8,87500000,121344000),(10,97500000,121344000),(16,103750000,121344000),(20,108750000,121344000),(22,113295454,121344000),(32,116420454,129433600),(34,119361630,129433600),(38,121993208,134801302),(40,124493208,134801302),(44,126765935,138465808),(50,128765935,138465808),(58,130490072,138465808),(64,132052572,138465808),(68,133523160,140886606),(76,134838949,140886606),(80,136088949,144499084),(88,137225312,144499084),(100,138225312,144499084),(110,139134402,147174993),(116,139996470,147174993),(128,140777720,149511104),(136,141513014,149511104),(152,142170908,151504586),(160,142795908,151504586),(170,143384143,151504586),(176,143952324,151504586),(190,144478639,151504586),(200,144978639,153034936),(220,145433184,153034936),(232,145864218,153034936),(242,146277441,154310228),(250,146677441,154310228),(256,147068066,154310228),(272,147435713,155453267),(274,147800676,155453267),(290,148145503,155453267),(304,148474450,155453267),(320,148786950,155453267),(340,149081067,155453267),(352,149365157,155453267),(374,149632536,156289038),(380,149895693,157115965),(400,150145693,157115965),(418,150384927,157115965),(440,150612199,157833390),(464,150827716,158516652),(484,151034327,158516652),(500,151234327,159153266),(512,151429639,159153266),(544,151613462,159153266),(548,151795943,159736245),(550,151977761,159736245),(578,152150771,160290885),(580,152323184,160290885),(608,152487657,160819898),(638,152644396,160819898),(640,152800646,160819898),(646,152955444,160819898),(680,153102502,160819898),(704,153244547,160819898),(722,153383051,160819898),(748,153516740,160819898),(760,153648318,160819898),(800,153773318,160819898),(836,153892935,160819898),(850,154010582,160819898),(880,154124218,160819898),(928,154231976,160819898),(950,154337239,160819898),(968,154440544,161152859),(986,154541963,161152859),(1000,154641963,161152859),(1024,154739619,161152859),(1088,154831530,161449642),(1096,154922770,161449642),(1100,155013679,161449642),(1102,155104423,161449642),(1156,155190928,161449642),(1160,155277134,161449642),(1210,155359778,161449642),(1216,155442014,161449642),(1250,155522014,161708376),(1276,155600383,161708376),(1280,155678508,161961441),(1292,155755907,162212545),(1306,155832476,162212545),(1360,155906005,162212545),(1370,155978997,162212545),(1408,156050019,162212545),(1444,156119271,162212545),(1450,156188236,162212545),(1496,156255080,162212545),(1520,156320869,162212545),(1600,156383369,162212545),(1672,156443177,162212545),(1682,156502630,162212545),(1700,156561453,162403609),(1760,156618271,162588369),(1856,156672150,162588369),(1870,156725625,162588369),(1900,156778256,162588369),(1936,156829908,162588369),(1972,156880617,162588369),(2000,156930617,162751121),(2048,156979445,162751121)] (fun r hr => (mem_insert.mp hr).elim (fun eq => eq ▸ (by norm_num : Nat.Prime 19)) (fun hr => (fun r hr => (mem_insert.mp hr).elim (fun eq => eq ▸ (by norm_num : Nat.Prime 11)) (fun hr => core_prime r hr)) r hr))
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4000 in
private theorem sample_11_23 : Sample (insert 23 (insert 11 core)) ((∏r∈(insert 23 (insert 11 core)),euler r)) := by
  apply reflected (insert 23 (insert 11 core)) 53340785274038300853760000 156985540 170598828 _ [(2,50000000,100000000),(4,75000000,100000000),(8,87500000,121344000),(10,97500000,121344000),(16,103750000,121344000),(20,108750000,132667823),(22,113295454,132667823),(32,116420454,141512345),(34,119361630,141512345),(40,121861630,141512345),(44,124134357,145359288),(46,126308270,145359288),(50,128308270,145359288),(58,130032407,145359288),(64,131594907,145359288),(68,133065495,147900605),(80,134315495,151692929),(88,135451858,151692929),(92,136538814,151692929),(100,137538814,151692929),(110,138447904,154502058),(116,139309972,154502058),(128,140091222,156954472),(136,140826516,156954472),(160,141451516,156954472),(170,142039751,156954472),(176,142607932,156954472),(184,143151410,156954472),(200,143651410,158539871),(220,144105955,158539871),(230,144540737,159930572),(232,144971771,159930572),(242,145384994,161263327),(250,145784994,161263327),(256,146175619,161263327),(272,146543266,162457871),(274,146908229,162457871),(290,147253056,162457871),(320,147565556,162457871),(340,147859673,162457871),(352,148143763,162457871),(368,148415502,163345619),(374,148682881,164223822),(400,148932881,164223822),(440,149160153,164973703),(460,149377544,164973703),(464,149593061,165687875),(484,149799672,165687875),(500,149999672,166353289),(506,150197300,166353289),(512,150392612,166353289),(544,150576435,166353289),(548,150758916,166962642),(550,150940734,166962642),(578,151113744,167542374),(580,151286157,167542374),(638,151442896,167542374),(640,151599146,167542374),(680,151746204,167542374),(704,151888249,167542374),(736,152024118,167542374),(748,152157807,167542374),(782,152285684,167542374),(800,152410684,167542374),(850,152528331,167542374),(880,152641967,167542374),(920,152750662,167907391),(928,152858420,167907391),(968,152961725,168255026),(986,153063144,168255026),(1000,153163144,168255026),(1012,153261958,168255026),(1024,153359614,168255026),(1058,153454131,168255026),(1088,153546042,168564888),(1096,153637282,168564888),(1100,153728191,168564888),(1150,153815147,168564888),(1156,153901652,168564888),(1160,153987858,168564888),(1210,154070502,168564888),(1250,154150502,168835025),(1276,154228871,168835025),(1280,154306996,169099243),(1306,154383565,169099243),(1334,154458527,169099243),(1360,154532056,169099243),(1370,154605048,169099243),(1408,154676070,169099243),(1450,154745035,169099243),(1472,154812969,169329310),(1496,154879813,169329310),(1564,154943751,169329310),(1600,155006251,169329310),(1682,155065704,169329310),(1700,155124527,169528756),(1760,155181345,169721622),(1840,155235692,169721622),(1856,155289571,169721622),(1870,155343046,169721622),(1936,155394698,169721622),(1972,155445407,169721622),(2000,155495407,169891514),(2024,155544814,169891514),(2048,155593642,169891514),(2116,155640900,169891514),(2176,155686855,169891514),(2192,155732475,169891514),(2200,155777929,169891514),(2300,155821407,169891514),(2312,155864659,170038607),(2320,155907762,170038607),(2420,155949084,170038607),(2500,155989084,170038607),(2530,156028609,170038607),(2552,156067793,170171971),(2560,156106855,170171971),(2612,156145139,170171971),(2662,156182704,170171971),(2668,156220185,170171971),(2720,156256949,170297190),(2722,156293686,170297190),(2740,156330182,170297190),(2750,156366545,170421133),(2816,156402056,170421133),(2890,156436658,170421133),(2900,156471140,170421133),(2944,156505107,170421133),(2992,156538529,170421133),(3014,156571707,170421133),(3128,156603676,170421133),(3190,156635023,170421133),(3200,156666273,170421133),(3364,156695999,170421133),(3400,156725410,170421133),(3520,156753819,170421133),(3680,156780992,170421133),(3712,156807931,170421133),(3740,156834668,170512317),(3872,156860494,170512317),(3910,156886069,170512317),(3944,156911423,170598828),(4000,156936423,170598828),(4048,156961126,170598828),(4096,156985540,170598828)] (fun r hr => (mem_insert.mp hr).elim (fun eq => eq ▸ (by norm_num : Nat.Prime 23)) (fun hr => (fun r hr => (mem_insert.mp hr).elim (fun eq => eq ▸ (by norm_num : Nat.Prime 11)) (fun hr => core_prime r hr)) r hr))
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4000 in
private theorem sample_11_31 : Sample (insert 31 (insert 11 core)) ((∏r∈(insert 31 (insert 11 core)),euler r)) := by
  apply reflected (insert 31 (insert 11 core)) 3236281678816651520000 153931332 162752809 _ [(2,50000000,100000000),(4,75000000,100000000),(8,87500000,121344000),(10,97500000,121344000),(16,103750000,121344000),(20,108750000,132667823),(22,113295454,132667823),(32,116420454,132667823),(34,119361630,132667823),(40,121861630,132667823),(44,124134357,136274332),(50,126134357,136274332),(58,127858494,136274332),(62,129471397,140816810),(64,131033897,140816810),(68,132504485,143278711),(80,133754485,146952525),(88,134890848,146952525),(100,135890848,146952525),(110,136799938,149673869),(116,137662006,149673869),(124,138468457,149673869),(128,139249707,152049645),(136,139985001,152049645),(160,140610001,152049645),(170,141198236,152049645),(176,141766417,152049645),(200,142266417,153585500),(220,142720962,153585500),(232,143151996,153585500),(242,143565219,154865380),(248,143968444,154865380),(250,144368444,154865380),(256,144759069,154865380),(272,145126716,156012531),(274,145491679,156012531),(290,145836506,156012531),(310,146159086,156012531),(320,146471586,156012531),(340,146765703,156012531),(352,147049793,156012531),(374,147317172,156851309),(400,147567172,156851309),(440,147794444,157567526),(464,148009961,158249637),(484,148216572,158249637),(496,148418184,158249637),(500,148618184,158885178),(512,148813496,158885178),(544,148997319,158885178),(548,149179800,159467175),(550,149361618,159467175),(578,149534628,160020881),(580,149707041,160020881),(620,149868331,160538748),(638,150025070,160538748),(640,150181320,160538748),(680,150328378,160538748),(682,150475005,160538748),(704,150617050,160538748),(748,150750739,160538748),(800,150875739,160538748),(850,150993386,160538748),(880,151107022,160538748),(928,151214780,160538748),(968,151318085,160871127),(986,151419504,160871127),(992,151520310,161196120),(1000,151620310,161196120),(1024,151717966,161196120),(1054,151812842,161196120),(1088,151904753,161492983),(1096,151995993,161492983),(1100,152086902,161492983),(1156,152173407,161492983),(1160,152259613,161492983),(1210,152342257,161492983),(1240,152422902,161492983),(1250,152502902,161751786),(1276,152581271,161751786),(1280,152659396,162004919),(1306,152735965,162004919),(1360,152809494,162004919),(1364,152882807,162004919),(1370,152955799,162004919),(1408,153026821,162004919),(1450,153095786,162004919),(1496,153162630,162004919),(1550,153227146,162214228),(1600,153289646,162214228),(1682,153349099,162214228),(1700,153407922,162405294),(1760,153464740,162590056),(1798,153520357,162590056),(1856,153574236,162590056),(1870,153627711,162590056),(1922,153679740,162590056),(1936,153731392,162590056),(1972,153782101,162590056),(1984,153832504,162590056),(2000,153882504,162752809),(2048,153931332,162752809)] (fun r hr => (mem_insert.mp hr).elim (fun eq => eq ▸ (by norm_num : Nat.Prime 31)) (fun hr => (fun r hr => (mem_insert.mp hr).elim (fun eq => eq ▸ (by norm_num : Nat.Prime 11)) (fun hr => core_prime r hr)) r hr))
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4000 in
private theorem sample_11_37 : Sample (insert 37 (insert 11 core)) ((∏r∈(insert 37 (insert 11 core)),euler r)) := by
  apply reflected (insert 37 (insert 11 core)) 138040708960601954383360000 154475427 170754521 _ [(2,50000000,100000000),(4,75000000,100000000),(8,87500000,121344000),(10,97500000,121344000),(16,103750000,121344000),(20,108750000,132667823),(22,113295454,132667823),(32,116420454,141512345),(34,119361630,141512345),(40,121861630,141512345),(44,124134357,145359288),(50,126134357,145359288),(58,127858494,145359288),(64,129420994,145359288),(68,130891582,147900605),(74,132242933,150090170),(80,133492933,153938636),(88,134629296,153938636),(100,135629296,153938636),(110,136538386,156789352),(116,137400454,156789352),(128,138181704,159278072),(136,138916998,159278072),(148,139592673,159278072),(160,140217673,159278072),(170,140805908,159278072),(176,141374089,159278072),(200,141874089,160886942),(220,142328634,160886942),(232,142759668,160886942),(242,143172891,162227667),(250,143572891,162227667),(256,143963516,162227667),(272,144331163,163429354),(274,144696126,163429354),(290,145040953,163429354),(296,145378790,163429354),(320,145691290,163429354),(340,145985407,163429354),(352,146269497,163429354),(370,146539767,163429354),(374,146807146,164308007),(400,147057146,164308007),(440,147284418,165058272),(464,147499935,165772810),(484,147706546,165772810),(500,147906546,166438565),(512,148101858,166438565),(544,148285681,166438565),(548,148468162,167048231),(550,148649980,167048231),(578,148822990,167628260),(580,148995403,167628260),(592,149164321,167628260),(638,149321060,167628260),(640,149477310,167628260),(680,149624368,167628260),(704,149766413,167628260),(740,149901548,168082538),(748,150035237,168082538),(800,150160237,168082538),(814,150283087,168082538),(850,150400734,168082538),(880,150514370,168082538),(928,150622128,168082538),(968,150725433,168430535),(986,150826852,168430535),(1000,150926852,168430535),(1024,151024508,168430535),(1088,151116419,168740721),(1096,151207659,168740721),(1100,151298568,168740721),(1156,151385073,168740721),(1160,151471279,168740721),(1184,151555738,168740721),(1210,151638382,168740721),(1250,151718382,169011139),(1258,151797873,169011139),(1276,151876242,169011139),(1280,151954367,169275633),(1306,152030936,169275633),(1360,152104465,169275633),(1370,152177457,169275633),(1408,152248479,169275633),(1450,152317444,169275633),(1480,152385011,169275633),(1496,152451855,169275633),(1600,152514355,169275633),(1628,152575780,169483845),(1682,152635233,169483845),(1700,152694056,169683473),(1760,152750874,169876515),(1850,152804928,169876515),(1856,152858807,169876515),(1870,152912282,169876515),(1936,152963934,169876515),(1972,153014643,169876515),(2000,153064643,170046562),(2048,153113471,170046562),(2146,153160069,170046562),(2176,153206024,170046562),(2192,153251644,170046562),(2200,153297098,170046562),(2312,153340350,170193789),(2320,153383453,170193789),(2368,153425682,170193789),(2420,153467004,170193789),(2500,153507004,170193789),(2516,153546749,170193789),(2552,153585933,170327275),(2560,153624995,170327275),(2612,153663279,170327275),(2662,153700844,170327275),(2720,153737608,170452608),(2722,153774345,170452608),(2738,153810868,170452608),(2740,153847364,170452608),(2750,153883727,170576664),(2816,153919238,170576664),(2890,153953840,170576664),(2900,153988322,170576664),(2960,154022105,170576664),(2992,154055527,170576664),(3014,154088705,170576664),(3190,154120052,170576664),(3200,154151302,170576664),(3256,154182014,170576664),(3364,154211740,170576664),(3400,154241151,170576664),(3520,154269560,170576664),(3700,154296587,170576664),(3712,154323526,170576664),(3740,154350263,170667931),(3872,154376089,170667931),(3944,154401443,170754521),(4000,154426443,170754521),(4070,154451013,170754521),(4096,154475427,170754521)] (fun r hr => (mem_insert.mp hr).elim (fun eq => eq ▸ (by norm_num : Nat.Prime 37)) (fun hr => (fun r hr => (mem_insert.mp hr).elim (fun eq => eq ▸ (by norm_num : Nat.Prime 11)) (fun hr => core_prime r hr)) r hr))
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4000 in
private theorem sample_11_41 : Sample (insert 41 (insert 11 core)) ((∏r∈(insert 41 (insert 11 core)),euler r)) := by
  apply reflected (insert 41 (insert 11 core)) 169500680615611311408640000 154065628 170843273 _ [(2,50000000,100000000),(4,75000000,100000000),(8,87500000,121344000),(10,97500000,121344000),(16,103750000,121344000),(20,108750000,132667823),(22,113295454,132667823),(32,116420454,141512345),(34,119361630,141512345),(40,121861630,141512345),(44,124134357,145359288),(50,126134357,145359288),(58,127858494,145359288),(64,129420994,145359288),(68,130891582,147900605),(80,132141582,151692929),(82,133361094,151692929),(88,134497457,151692929),(100,135497457,151692929),(110,136406547,154502058),(116,137268615,154502058),(128,138049865,156954472),(136,138785159,156954472),(160,139410159,156954472),(164,140019915,158892182),(170,140608150,158892182),(176,141176331,158892182),(200,141676331,160497154),(220,142130876,160497154),(232,142561910,160497154),(242,142975133,161834631),(250,143375133,161834631),(256,143765758,161834631),(272,144133405,163033407),(274,144498368,163033407),(290,144843195,163033407),(320,145155695,163033407),(328,145460573,163033407),(340,145754690,163033407),(352,146038780,163033407),(374,146306159,163909931),(400,146556159,163909931),(410,146800061,164713412),(440,147027333,165465529),(464,147242850,166181830),(484,147449461,166181830),(500,147649461,166849227),(512,147844773,166849227),(544,148028596,166849227),(548,148211077,167460397),(550,148392895,167460397),(578,148565905,168041857),(580,148738318,168041857),(638,148895057,168041857),(640,149051307,168041857),(656,149203746,168041857),(680,149350804,168041857),(704,149492849,168041857),(748,149626538,168041857),(800,149751538,168041857),(820,149873489,168041857),(850,149991136,168041857),(880,150104772,168041857),(902,150215636,168041857),(928,150323394,168041857),(968,150426699,168389770),(986,150528118,168389770),(1000,150628118,168389770),(1024,150725774,168389770),(1088,150817685,168699881),(1096,150908925,168699881),(1100,150999834,168699881),(1156,151086339,168699881),(1160,151172545,168699881),(1210,151255189,168699881),(1250,151335189,168970234),(1276,151413558,168970234),(1280,151491683,169234664),(1306,151568252,169234664),(1312,151644471,169234664),(1360,151718000,169234664),(1370,151790992,169234664),(1394,151862728,169234664),(1408,151933750,169234664),(1450,152002715,169234664),(1496,152069559,169234664),(1600,152132059,169234664),(1640,152193034,169234664),(1682,152252487,169234664),(1700,152311310,169433999),(1760,152368128,169626757),(1804,152423560,169626757),(1856,152477439,169626757),(1870,152530914,169626757),(1936,152582566,169626757),(1972,152633275,169626757),(2000,152683275,169796554),(2048,152732103,169796554),(2050,152780883,169796554),(2176,152826838,169796554),(2192,152872458,169796554),(2200,152917912,169796554),(2312,152961164,169943565),(2320,153004267,169943565),(2378,153046319,170086616),(2420,153087641,170086616),(2500,153127641,170086616),(2552,153166825,170220018),(2560,153205887,170220018),(2612,153244171,170220018),(2624,153282280,170220018),(2662,153319845,170220018),(2720,153356609,170345272),(2722,153393346,170345272),(2740,153429842,170345272),(2750,153466205,170469250),(2788,153502073,170469250),(2816,153537584,170469250),(2890,153572186,170469250),(2900,153606668,170469250),(2992,153640090,170469250),(3014,153673268,170469250),(3190,153704615,170469250),(3200,153735865,170469250),(3280,153766352,170469250),(3362,153796096,170570720),(3364,153825822,170570720),(3400,153855233,170570720),(3520,153883642,170570720),(3608,153911358,170665324),(3712,153938297,170665324),(3740,153965034,170756638),(3872,153990860,170756638),(3944,154016214,170843273),(4000,154041214,170843273),(4096,154065628,170843273)] (fun r hr => (mem_insert.mp hr).elim (fun eq => eq ▸ (by norm_num : Nat.Prime 41)) (fun hr => (fun r hr => (mem_insert.mp hr).elim (fun eq => eq ▸ (by norm_num : Nat.Prime 11)) (fun hr => core_prime r hr)) r hr))
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4000 in
private theorem sample_11_43 : Sample (insert 43 (insert 11 core)) ((∏r∈(insert 43 (insert 11 core)),euler r)) := by
  apply reflected (insert 43 (insert 11 core)) 144807608937685760000 152591280 162869232 _ [(2,50000000,100000000),(4,75000000,100000000),(8,87500000,121344000),(10,97500000,121344000),(16,103750000,121344000),(20,108750000,132667823),(22,113295454,132667823),(32,116420454,141512345),(34,119361630,141512345),(40,121861630,141512345),(44,124134357,141512345),(50,126134357,141512345),(58,127858494,141512345),(64,129420994,141512345),(68,130891582,143986406),(80,132141582,147678366),(86,133304372,147678366),(88,134440735,147678366),(100,135440735,147678366),(110,136349825,150413151),(116,137211893,150413151),(128,137993143,152800662),(136,138728437,152800662),(160,139353437,152800662),(170,139941672,152800662),(172,140523067,152800662),(176,141091248,152800662),(200,141591248,154344104),(220,142045793,154344104),(232,142476827,154344104),(242,142890050,155630305),(250,143290050,155630305),(256,143680675,155630305),(272,144048322,156783123),(274,144413285,156783123),(290,144758112,156783123),(320,145070612,156783123),(340,145364729,156783123),(344,145655426,156783123),(352,145939516,156783123),(374,146206895,157626044),(400,146456895,157626044),(430,146689453,157626044),(440,146916725,158345798),(464,147132242,159031278),(484,147338853,159031278),(500,147538853,159669958),(512,147734165,159669958),(544,147917988,159669958),(548,148100469,160254830),(550,148282287,160254830),(578,148455297,160811271),(580,148627710,160811271),(638,148784449,160811271),(640,148940699,160811271),(680,149087757,160811271),(688,149233105,160811271),(704,149375150,160811271),(748,149508839,160811271),(800,149633839,160811271),(850,149751486,160811271),(860,149867765,161186123),(880,149981401,161186123),(928,150089159,161186123),(946,150194867,161186123),(968,150298172,161519842),(986,150399591,161519842),(1000,150499591,161519842),(1024,150597247,161519842),(1088,150689158,161817301),(1096,150780398,161817301),(1100,150871307,161817301),(1156,150957812,161817301),(1160,151044018,161817301),(1210,151126662,161817301),(1250,151206662,162076624),(1276,151285031,162076624),(1280,151363156,162330266),(1306,151439725,162330266),(1360,151513254,162330266),(1370,151586246,162330266),(1376,151658920,162330266),(1408,151729942,162330266),(1450,151798907,162330266),(1462,151867306,162330266),(1496,151934150,162330266),(1600,151996650,162330266),(1682,152056103,162330266),(1700,152114926,162521468),(1720,152173065,162521468),(1760,152229883,162706362),(1856,152283762,162706362),(1870,152337237,162706362),(1892,152390091,162706362),(1936,152441743,162706362),(1972,152492452,162706362),(2000,152542452,162869232),(2048,152591280,162869232)] (fun r hr => (mem_insert.mp hr).elim (fun eq => eq ▸ (by norm_num : Nat.Prime 43)) (fun hr => (fun r hr => (mem_insert.mp hr).elim (fun eq => eq ▸ (by norm_num : Nat.Prime 11)) (fun hr => core_prime r hr)) r hr))
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4000 in
private theorem sample_11_47 : Sample (insert 47 (insert 11 core)) ((∏r∈(insert 47 (insert 11 core)),euler r)) := by
  apply reflected (insert 47 (insert 11 core)) 4739162396748204423680000 153596721 168765732 _ [(2,50000000,100000000),(4,75000000,100000000),(8,87500000,121344000),(10,97500000,121344000),(16,103750000,121344000),(20,108750000,132667823),(22,113295454,132667823),(32,116420454,141512345),(34,119361630,141512345),(40,121861630,141512345),(44,124134357,145359288),(50,126134357,145359288),(58,127858494,145359288),(64,129420994,145359288),(68,130891582,147900605),(80,132141582,151692929),(88,133277945,151692929),(94,134341774,151692929),(100,135341774,151692929),(110,136250864,154502058),(116,137112932,154502058),(128,137894182,156954472),(136,138629476,156954472),(160,139254476,156954472),(170,139842711,156954472),(176,140410892,156954472),(188,140942806,156954472),(200,141442806,158539871),(220,141897351,158539871),(232,142328385,158539871),(242,142741608,159861037),(250,143141608,159861037),(256,143532233,159861037),(272,143899880,161045193),(274,144264843,161045193),(290,144609670,161045193),(320,144922170,161045193),(340,145216287,161045193),(352,145500377,161045193),(374,145767756,161911028),(376,146033713,161911028),(400,146283713,161911028),(440,146510985,162650348),(464,146726502,163354463),(470,146939267,163354463),(484,147145878,163354463),(500,147345878,164010506),(512,147541190,164010506),(544,147725013,164010506),(548,147907494,164611278),(550,148089312,164611278),(578,148262322,165182845),(580,148434735,165182845),(638,148591474,165182845),(640,148747724,165182845),(680,148894782,165182845),(704,149036827,165182845),(748,149170516,165182845),(752,149303494,165623333),(800,149428494,165623333),(850,149546141,165623333),(880,149659777,165623333),(928,149767535,165623333),(940,149873917,165623333),(968,149977222,165966239),(986,150078641,165966239),(1000,150178641,165966239),(1024,150276297,165966239),(1034,150373008,166287879),(1088,150464919,166594119),(1096,150556159,166594119),(1100,150647068,166594119),(1156,150733573,166594119),(1160,150819779,166594119),(1210,150902423,166594119),(1250,150982423,166861097),(1276,151060792,166861097),(1280,151138917,167122226),(1306,151215486,167122226),(1360,151289015,167122226),(1370,151362007,167122226),(1408,151433029,167122226),(1450,151501994,167122226),(1496,151568838,167122226),(1504,151635327,167122226),(1598,151697905,167331653),(1600,151760405,167331653),(1682,151819858,167331653),(1700,151878681,167528746),(1760,151935499,167719337),(1856,151989378,167719337),(1870,152042853,167719337),(1880,152096044,167897952),(1936,152147696,167897952),(1972,152198405,167897952),(2000,152248405,168066019),(2048,152297233,168066019),(2068,152345588,168066019),(2176,152391543,168066019),(2192,152437163,168066019),(2200,152482617,168066019),(2312,152525869,168211531),(2320,152568972,168211531),(2350,152611525,168211531),(2420,152652847,168211531),(2500,152692847,168211531),(2552,152732031,168343462),(2560,152771093,168343462),(2612,152809377,168343462),(2662,152846942,168343462),(2720,152883706,168467336),(2722,152920443,168467336),(2726,152957126,168467336),(2740,152993622,168467336),(2750,153029985,168589947),(2816,153065496,168589947),(2890,153100098,168589947),(2900,153134580,168589947),(2992,153168002,168589947),(3008,153201246,168589947),(3014,153234424,168589947),(3190,153265771,168589947),(3196,153297060,168589947),(3200,153328310,168589947),(3364,153358036,168589947),(3400,153387447,168589947),(3520,153415856,168589947),(3712,153442795,168589947),(3740,153469532,168680151),(3760,153496127,168680151),(3872,153521953,168680151),(3944,153547307,168765732),(4000,153572307,168765732),(4096,153596721,168765732)] (fun r hr => (mem_insert.mp hr).elim (fun eq => eq ▸ (by norm_num : Nat.Prime 47)) (fun hr => (fun r hr => (mem_insert.mp hr).elim (fun eq => eq ▸ (by norm_num : Nat.Prime 11)) (fun hr => core_prime r hr)) r hr))
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4000 in
private theorem sample_11_53 : Sample (insert 53 (insert 11 core)) ((∏r∈(insert 53 (insert 11 core)),euler r)) := by
  apply reflected (insert 53 (insert 11 core)) 5344161851652230520320000 153254853 169486726 _ [(2,50000000,100000000),(4,75000000,100000000),(8,87500000,121344000),(10,97500000,121344000),(16,103750000,121344000),(20,108750000,132667823),(22,113295454,132667823),(32,116420454,141512345),(34,119361630,141512345),(40,121861630,141512345),(44,124134357,145359288),(50,126134357,145359288),(58,127858494,145359288),(64,129420994,145359288),(68,130891582,147900605),(80,132141582,151692929),(88,133277945,151692929),(100,134277945,151692929),(106,135221341,151692929),(110,136130431,154502058),(116,136992499,154502058),(128,137773749,156954472),(136,138509043,156954472),(160,139134043,156954472),(170,139722278,156954472),(176,140290459,156954472),(200,140790459,158539871),(212,141262157,160049775),(220,141716702,160049775),(232,142147736,160049775),(242,142560959,161383524),(250,142960959,161383524),(256,143351584,161383524),(272,143719231,162578958),(274,144084194,162578958),(290,144429021,162578958),(320,144741521,162578958),(340,145035638,162578958),(352,145319728,162578958),(374,145587107,163453039),(400,145837107,163453039),(424,146072956,163453039),(440,146300228,164199400),(464,146515745,164910220),(484,146722356,164910220),(500,146922356,165572511),(512,147117668,165572511),(530,147306347,165572511),(544,147490170,165572511),(548,147672651,166179004),(550,147854469,166179004),(578,148027479,166756015),(580,148199892,166756015),(638,148356631,166756015),(640,148512881,166756015),(680,148659939,166756015),(704,148801984,166756015),(748,148935673,166756015),(800,149060673,166756015),(848,149178597,166756015),(850,149296244,166756015),(880,149409880,166756015),(928,149517638,166756015),(968,149620943,167101266),(986,149722362,167101266),(1000,149822362,167101266),(1024,149920018,167101266),(1060,150014357,167101266),(1088,150106268,167409004),(1096,150197508,167409004),(1100,150288417,167409004),(1156,150374922,167409004),(1160,150461128,167409004),(1166,150546891,167409004),(1210,150629535,167409004),(1250,150709535,167677288),(1276,150787904,167677288),(1280,150866029,167939694),(1306,150942598,167939694),(1360,151016127,167939694),(1370,151089119,167939694),(1408,151160141,167939694),(1450,151229106,167939694),(1496,151295950,167939694),(1600,151358450,167939694),(1682,151417903,167939694),(1696,151476865,167939694),(1700,151535688,168137503),(1760,151592506,168328786),(1802,151647999,168515818),(1856,151701878,168515818),(1870,151755353,168515818),(1936,151807005,168515818),(1972,151857714,168515818),(2000,151907714,168684503),(2048,151956542,168684503),(2120,152003711,168684503),(2176,152049666,168684503),(2192,152095286,168684503),(2200,152140740,168684503),(2312,152183992,168830551),(2320,152227095,168830551),(2332,152269976,168830551),(2420,152311298,168830551),(2500,152351298,168830551),(2552,152390482,168962968),(2560,152429544,168962968),(2612,152467828,168962968),(2650,152505563,168962968),(2662,152543128,168962968),(2720,152579892,169087297),(2722,152616629,169087297),(2740,152653125,169087297),(2750,152689488,169210360),(2816,152724999,169210360),(2890,152759601,169210360),(2900,152794083,169210360),(2992,152827505,169210360),(3014,152860683,169210360),(3074,152893213,169210360),(3190,152924560,169210360),(3200,152955810,169210360),(3364,152985536,169210360),(3392,153015017,169310190),(3400,153044428,169310190),(3520,153072837,169310190),(3604,153100583,169310190),(3712,153127522,169310190),(3740,153154259,169400779),(3872,153180085,169400779),(3944,153205439,169486726),(4000,153230439,169486726),(4096,153254853,169486726)] (fun r hr => (mem_insert.mp hr).elim (fun eq => eq ▸ (by norm_num : Nat.Prime 53)) (fun hr => (fun r hr => (mem_insert.mp hr).elim (fun eq => eq ▸ (by norm_num : Nat.Prime 11)) (fun hr => core_prime r hr)) r hr))
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4000 in
private theorem sample_11_59 : Sample (insert 59 (insert 11 core)) ((∏r∈(insert 59 (insert 11 core)),euler r)) := by
  apply reflected (insert 59 (insert 11 core)) 198689509937754880000 151727513 167165262 _ [(2,50000000,100000000),(4,75000000,100000000),(8,87500000,121344000),(10,97500000,121344000),(16,103750000,121344000),(20,108750000,132667823),(22,113295454,132667823),(32,116420454,141512345),(34,119361630,141512345),(40,121861630,141512345),(44,124134357,145359288),(50,126134357,145359288),(58,127858494,145359288),(64,129420994,145359288),(68,130891582,147900605),(80,132141582,151692929),(88,133277945,151692929),(100,134277945,151692929),(110,135187035,154502058),(116,136049103,154502058),(118,136896560,154502058),(128,137677810,156954472),(136,138413104,156954472),(160,139038104,156954472),(170,139626339,156954472),(176,140194520,156954472),(200,140694520,158539871),(220,141149065,158539871),(232,141580099,158539871),(236,142003827,158539871),(242,142417050,159861037),(250,142817050,159861037),(256,143207675,159861037),(272,143575322,161045193),(274,143940285,161045193),(290,144285112,161045193),(320,144597612,161045193),(340,144891729,161045193),(352,145175819,161045193),(374,145443198,161911028),(400,145693198,161911028),(440,145920470,162650348),(464,146135987,163354463),(472,146347851,163354463),(484,146554462,163354463),(500,146754462,164010506),(512,146949774,164010506),(544,147133597,164010506),(548,147316078,164611278),(550,147497896,164611278),(578,147670906,165182845),(580,147843319,165182845),(590,148012810,165182845),(638,148169549,165182845),(640,148325799,165182845),(680,148472857,165182845),(704,148614902,165182845),(748,148748591,165182845),(800,148873591,165182845),(850,148991238,165182845),(880,149104874,165182845),(928,149212632,165182845),(944,149318564,165182845),(968,149421869,165524839),(986,149523288,165524839),(1000,149623288,165524839),(1024,149720944,165524839),(1088,149812855,165829673),(1096,149904095,165829673),(1100,149995004,165829673),(1156,150081509,165829673),(1160,150167715,165829673),(1180,150252460,165829673),(1210,150335104,165829673),(1250,150415104,166095426),(1276,150493473,166095426),(1280,150571598,166355357),(1298,150648639,166612079),(1306,150725208,166612079),(1360,150798737,166612079),(1370,150871729,166612079),(1408,150942751,166612079),(1450,151011716,166612079),(1496,151078560,166612079),(1600,151141060,166612079),(1682,151200513,166612079),(1700,151259336,166808325),(1760,151316154,166998096),(1856,151370033,166998096),(1870,151423508,166998096),(1888,151476474,166998096),(1936,151528126,166998096),(1972,151578835,166998096),(2000,151628835,167165262),(2006,151678685,167165262),(2048,151727513,167165262)] (fun r hr => (mem_insert.mp hr).elim (fun eq => eq ▸ (by norm_num : Nat.Prime 59)) (fun hr => (fun r hr => (mem_insert.mp hr).elim (fun eq => eq ▸ (by norm_num : Nat.Prime 11)) (fun hr => core_prime r hr)) r hr))
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4000 in
private theorem sample_11_61 : Sample (insert 61 (insert 11 core)) ((∏r∈(insert 61 (insert 11 core)),euler r)) := by
  apply reflected (insert 61 (insert 11 core)) 205424747562763520000 151612969 167766442 _ [(2,50000000,100000000),(4,75000000,100000000),(8,87500000,121344000),(10,97500000,121344000),(16,103750000,121344000),(20,108750000,132667823),(22,113295454,132667823),(32,116420454,141512345),(34,119361630,141512345),(40,121861630,141512345),(44,124134357,145359288),(50,126134357,145359288),(58,127858494,145359288),(64,129420994,145359288),(68,130891582,147900605),(80,132141582,151692929),(88,133277945,151692929),(100,134277945,151692929),(110,135187035,154502058),(116,136049103,154502058),(122,136868775,154502058),(128,137650025,156954472),(136,138385319,156954472),(160,139010319,156954472),(170,139598554,156954472),(176,140166735,156954472),(200,140666735,158539871),(220,141121280,158539871),(232,141552314,158539871),(242,141965537,159861037),(244,142375373,159861037),(250,142775373,159861037),(256,143165998,159861037),(272,143533645,161045193),(274,143898608,161045193),(290,144243435,161045193),(320,144555935,161045193),(340,144850052,161045193),(352,145134142,161045193),(374,145401521,161911028),(400,145651521,161911028),(440,145878793,162650348),(464,146094310,163354463),(484,146300921,163354463),(488,146505839,164026704),(500,146705839,164685446),(512,146901151,164685446),(544,147084974,164685446),(548,147267455,165288690),(550,147449273,165288690),(578,147622283,165862610),(580,147794696,165862610),(610,147958630,165862610),(638,148115369,165862610),(640,148271619,165862610),(680,148418677,165862610),(704,148560722,165862610),(748,148694411,165862610),(800,148819411,165862610),(850,148937058,165862610),(880,149050694,165862610),(928,149158452,165862610),(968,149261757,166206011),(976,149364216,166206011),(986,149465635,166206011),(1000,149565635,166206011),(1024,149663291,166206011),(1088,149755202,166512100),(1096,149846442,166512100),(1100,149937351,166512100),(1156,150023856,166512100),(1160,150110062,166512100),(1210,150192706,166512100),(1220,150274673,166512100),(1250,150354673,166778947),(1276,150433042,166778947),(1280,150511167,167039947),(1306,150587736,167039947),(1342,150662251,167039947),(1360,150735780,167039947),(1370,150808772,167039947),(1408,150879794,167039947),(1450,150948759,167039947),(1496,151015603,167039947),(1600,151078103,167039947),(1682,151137556,167039947),(1700,151196379,167236697),(1760,151253197,167426955),(1856,151307076,167426955),(1870,151360551,167426955),(1936,151412203,167426955),(1952,151463432,167598675),(1972,151514141,167598675),(2000,151564141,167766442),(2048,151612969,167766442)] (fun r hr => (mem_insert.mp hr).elim (fun eq => eq ▸ (by norm_num : Nat.Prime 61)) (fun hr => (fun r hr => (mem_insert.mp hr).elim (fun eq => eq ▸ (by norm_num : Nat.Prime 11)) (fun hr => core_prime r hr)) r hr))
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4000 in
private theorem sample_13 : Sample (insert 13 core) ((∏r∈(insert 13 core),euler r)*euler 37) := by
  apply reflected (insert 13 core) 1664392439799831372800000 149267120 160913672 _ [(2,50000000,100000000),(4,75000000,100000000),(8,87500000,121344000),(10,97500000,121344000),(16,103750000,121344000),(20,108750000,132667823),(26,112596153,132667823),(32,115721153,141512345),(34,118662329,141512345),(40,121162329,141512345),(50,123162329,141512345),(52,125085405,141512345),(58,126809542,141512345),(64,128372042,141512345),(68,129842630,143986406),(80,131092630,147678366),(100,132092630,147678366),(104,133054168,149449562),(116,133916236,149449562),(128,134697486,151821778),(130,135466716,151821778),(136,136202010,151821778),(160,136827010,151821778),(170,137415245,151821778),(200,137915245,153355332),(208,138396014,153355332),(232,138827048,153355332),(250,139227048,153355332),(256,139617673,153355332),(260,140002288,153355332),(272,140369935,154491298),(274,140734898,154491298),(290,141079725,154491298),(320,141392225,154491298),(338,141688082,155410890),(340,141982199,155410890),(400,142232199,155410890),(416,142472583,155410890),(442,142698827,155410890),(464,142914344,156083665),(500,143114344,156710508),(512,143309656,156710508),(520,143501963,156710508),(544,143685786,156710508),(548,143868267,157284540),(578,144041277,157830667),(580,144213690,157830667),(640,144369940,157830667),(650,144523786,157830667),(676,144671714,157830667),(680,144818772,157830667),(754,144951397,157830667),(800,145076397,157830667),(832,145196589,157830667),(850,145314236,157830667),(884,145427358,158188560),(928,145535116,158188560),(986,145636535,158188560),(1000,145736535,158188560),(1024,145834191,158188560),(1040,145930344,158493355),(1088,146022255,158785240),(1096,146113495,158785240),(1156,146200000,158785240),(1160,146286206,158785240),(1250,146366206,159039704),(1280,146444331,159288593),(1300,146521254,159288593),(1306,146597823,159288593),(1352,146671787,159288593),(1360,146745316,159288593),(1370,146818308,159288593),(1450,146887273,159288593),(1508,146953585,159288593),(1600,147016085,159288593),(1664,147076181,159480277),(1682,147135634,159480277),(1690,147194805,159480277),(1700,147253628,159668122),(1768,147310189,159668122),(1856,147364068,159668122),(1972,147414777,159668122),(2000,147464777,159827950),(2048,147513605,159827950),(2080,147561681,159827950),(2176,147607636,159827950),(2192,147653256,159827950),(2210,147698504,159827950),(2312,147741756,159966330),(2320,147784859,159966330),(2500,147824859,159966330),(2560,147863921,159966330),(2600,147902382,159966330),(2612,147940666,159966330),(2704,147977648,159966330),(2720,148014412,160084039),(2722,148051149,160084039),(2740,148087645,160084039),(2890,148122247,160084039),(2900,148156729,160084039),(3016,148189885,160084039),(3200,148221135,160084039),(3250,148251904,160084039),(3328,148281952,160084039),(3364,148311678,160084039),(3380,148341263,160084039),(3400,148370674,160084039),(3536,148398954,160084039),(3562,148427028,160084039),(3712,148453967,160084039),(3770,148480492,160169010),(3944,148505846,160250273),(4000,148530846,160250273),(4096,148555260,160250273),(4160,148579298,160327354),(4250,148602827,160327354),(4352,148625804,160327354),(4384,148648614,160327354),(4394,148671372,160327354),(4420,148693996,160327354),(4624,148715622,160327354),(4640,148737173,160396491),(4658,148758641,160465390),(4930,148778924,160465390),(5000,148798924,160529602),(5120,148818455,160592334),(5200,148837685,160592334),(5224,148856827,160592334),(5408,148875318,160651747),(5440,148893700,160651747),(5444,148912068,160710789),(5480,148930316,160769464),(5746,148947719,160769464),(5780,148965020,160825113),(5800,148982261,160825113),(6032,148998839,160825113),(6250,149014839,160825113),(6400,149030464,160825113),(6500,149045848,160825113),(6530,149061161,160874386),(6656,149076185,160874386),(6728,149091048,160874386),(6760,149105840,160874386),(6800,149120545,160874386),(6850,149135143,160874386),(7072,149149283,160874386),(7124,149163320,160874386),(7250,149177113,160874386),(7424,149190582,160874386),(7514,149203890,160874386),(7540,149217152,160874386),(7888,149229829,160874386),(7946,149242413,160874386),(8000,149254913,160874386),(8192,149267120,160913672)] (fun r hr => (mem_insert.mp hr).elim (fun eq => eq ▸ (by norm_num : Nat.Prime 13)) (fun hr => core_prime r hr))
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4000 in
private theorem sample_13_19 : Sample (insert 19 (insert 13 core)) ((∏r∈(insert 19 (insert 13 core)),euler r)) := by
  apply reflected (insert 19 (insert 13 core)) 8966444898944000 152556130 154010350 _ [(2,50000000,100000000),(4,75000000,100000000),(8,87500000,121344000),(10,97500000,121344000),(16,103750000,121344000),(20,108750000,121344000),(26,112596153,121344000),(32,115721153,129433600),(34,118662329,129433600),(38,121293907,134801302),(40,123793907,134801302),(50,125793907,134801302),(52,127716983,134801302),(58,129441120,134801302),(64,131003620,134801302),(68,132474208,137158034),(76,133789997,137158034),(80,135039997,140674907),(100,136039997,140674907),(104,137001535,142362106),(116,137863603,142362106),(128,138644853,144621822),(130,139414083,144621822),(136,140149377,144621822),(152,140807271,146550113),(160,141432271,146550113),(170,142020506,146550113),(190,142546821,146550113),(200,143046821,148030418),(208,143527590,148030418),(232,143958624,148030418),(250,144358624,148030418),(256,144749249,148030418),(260,145133864,148030418),(272,145501511,149126940),(274,145866474,149126940),(290,146211301,149126940),(304,146540248,149126940),(320,146852748,149126940),(338,147148605,150014601),(340,147442722,150014601),(380,147705879,150808330),(400,147955879,150808330),(416,148196263,150808330),(442,148422507,150808330),(464,148638024,151461180),(494,148840453,151461180),(500,149040453,152069458),(512,149235765,152069458),(520,149428072,152069458),(544,149611895,152069458),(548,149794376,152626489),(578,149967386,153156443),(580,150139799,153156443),(608,150304272,153661910),(640,150460522,153661910),(646,150615320,153661910),(650,150769166,153661910),(676,150917094,153661910),(680,151064152,153661910),(722,151202656,153661910),(754,151335281,153661910),(760,151466859,153661910),(800,151591859,153661910),(832,151712051,153661910),(850,151829698,153661910),(884,151942820,154010350),(928,152050578,154010350),(950,152155841,154010350),(986,152257260,154010350),(988,152358474,154010350),(1000,152458474,154010350),(1024,152556130,154010350)] (fun r hr => (mem_insert.mp hr).elim (fun eq => eq ▸ (by norm_num : Nat.Prime 19)) (fun hr => (fun r hr => (mem_insert.mp hr).elim (fun eq => eq ▸ (by norm_num : Nat.Prime 13)) (fun hr => core_prime r hr)) r hr))
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4000 in
private theorem sample_13_23 : Sample (insert 23 (insert 13 core)) ((∏r∈(insert 23 (insert 13 core)),euler r)) := by
  apply reflected (insert 23 (insert 13 core)) 2488169334352881920000 153307795 162685212 _ [(2,50000000,100000000),(4,75000000,100000000),(8,87500000,121344000),(10,97500000,121344000),(16,103750000,121344000),(20,108750000,132667823),(26,112596153,132667823),(32,115721153,141512345),(34,118662329,141512345),(40,121162329,141512345),(46,123336242,141512345),(50,125336242,141512345),(52,127259318,141512345),(58,128983455,141512345),(64,130545955,141512345),(68,132016543,143986406),(80,133266543,147678366),(92,134353499,147678366),(100,135353499,147678366),(104,136315037,149449562),(116,137177105,149449562),(128,137958355,151821778),(130,138727585,151821778),(136,139462879,151821778),(160,140087879,151821778),(170,140676114,151821778),(184,141219592,151821778),(200,141719592,153355332),(208,142200361,153355332),(230,142635143,154700555),(232,143066177,154700555),(250,143466177,154700555),(256,143856802,154700555),(260,144241417,154700555),(272,144609064,155846486),(274,144974027,155846486),(290,145318854,155846486),(320,145631354,155846486),(338,145927211,156774144),(340,146221328,156774144),(368,146493067,157630834),(400,146743067,157630834),(416,146983451,157630834),(442,147209695,157630834),(460,147427086,157630834),(464,147642603,158313219),(500,147842603,158949016),(512,148037915,158949016),(520,148230222,158949016),(544,148414045,158949016),(548,148596526,159531247),(578,148769536,160085175),(580,148941949,160085175),(598,149109173,160085175),(640,149265423,160085175),(650,149419269,160085175),(676,149567197,160085175),(680,149714255,160085175),(736,149850124,160085175),(754,149982749,160085175),(782,150110626,160085175),(800,150235626,160085175),(832,150355818,160085175),(850,150473465,160085175),(884,150586587,160448180),(920,150695282,160797741),(928,150803040,160797741),(986,150904459,160797741),(1000,151004459,160797741),(1024,151102115,160797741),(1040,151198268,161107564),(1058,151292785,161107564),(1088,151384696,161404264),(1096,151475936,161404264),(1150,151562892,161404264),(1156,151649397,161404264),(1160,151735603,161404264),(1196,151819215,161404264),(1250,151899215,161662925),(1280,151977340,161915919),(1300,152054263,161915919),(1306,152130832,161915919),(1334,152205794,161915919),(1352,152279758,161915919),(1360,152353287,161915919),(1370,152426279,161915919),(1450,152495244,161915919),(1472,152563178,162136213),(1508,152629490,162136213),(1564,152693428,162136213),(1600,152755928,162136213),(1664,152816024,162331323),(1682,152875477,162331323),(1690,152934648,162331323),(1700,152993471,162522526),(1768,153050032,162522526),(1840,153104379,162522526),(1856,153158258,162522526),(1972,153208967,162522526),(2000,153258967,162685212),(2048,153307795,162685212)] (fun r hr => (mem_insert.mp hr).elim (fun eq => eq ▸ (by norm_num : Nat.Prime 23)) (fun hr => (fun r hr => (mem_insert.mp hr).elim (fun eq => eq ▸ (by norm_num : Nat.Prime 13)) (fun hr => core_prime r hr)) r hr))
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4000 in
private theorem sample_13_31 : Sample (insert 31 (insert 13 core)) ((∏r∈(insert 31 (insert 13 core)),euler r)) := by
  apply reflected (insert 31 (insert 13 core)) 769971722624000 149567127 154051694 _ [(2,50000000,100000000),(4,75000000,100000000),(8,87500000,121344000),(10,97500000,121344000),(16,103750000,121344000),(20,108750000,132667823),(26,112596153,132667823),(32,115721153,132667823),(34,118662329,132667823),(40,121162329,132667823),(50,123162329,132667823),(52,125085405,132667823),(58,126809542,132667823),(62,128422445,137090084),(64,129984945,137090084),(68,131455533,139486830),(80,132705533,143063416),(100,133705533,143063416),(104,134667071,144779262),(116,135529139,144779262),(124,136335590,144779262),(128,137116840,147077346),(130,137886070,147077346),(136,138621364,147077346),(160,139246364,147077346),(170,139834599,147077346),(200,140334599,148562976),(208,140815368,148562976),(232,141246402,148562976),(248,141649627,148562976),(250,142049627,148562976),(256,142440252,148562976),(260,142824867,148562976),(272,143192514,149663443),(274,143557477,149663443),(290,143902304,149663443),(310,144224884,149663443),(320,144537384,149663443),(338,144833241,150554297),(340,145127358,150554297),(400,145377358,150554297),(416,145617742,150554297),(442,145843986,150554297),(464,146059503,151206048),(496,146261115,151206048),(500,146461115,151813302),(512,146656427,151813302),(520,146848734,151813302),(544,147032557,151813302),(548,147215038,152369395),(578,147388048,152898456),(580,147560461,152898456),(620,147721751,153393274),(640,147878001,153393274),(650,148031847,153393274),(676,148179775,153393274),(680,148326833,153393274),(754,148459458,153393274),(800,148584458,153393274),(806,148708527,153393274),(832,148828719,153393274),(850,148946366,153393274),(884,149059488,153741105),(928,149167246,153741105),(986,149268665,153741105),(992,149369471,154051694),(1000,149469471,154051694),(1024,149567127,154051694)] (fun r hr => (mem_insert.mp hr).elim (fun eq => eq ▸ (by norm_num : Nat.Prime 31)) (fun hr => (fun r hr => (mem_insert.mp hr).elim (fun eq => eq ▸ (by norm_num : Nat.Prime 13)) (fun hr => core_prime r hr)) r hr))
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4000 in
private theorem sample_19 : Sample (insert 19 core) ((∏r∈(insert 19 core),euler r)*euler 29) := by
  apply reflected (insert 19 core) 10047193316645120000 143892886 152266097 _ [(2,50000000,100000000),(4,75000000,100000000),(8,87500000,121344000),(10,97500000,121344000),(16,103750000,121344000),(20,108750000,121344000),(32,111875000,129433600),(34,114816176,129433600),(38,117447754,134801302),(40,119947754,134801302),(50,121947754,134801302),(58,123671891,134801302),(64,125234391,134801302),(68,126704979,137158034),(76,128020768,137158034),(80,129270768,140674907),(100,130270768,140674907),(116,131132836,140674907),(128,131914086,142907843),(136,132649380,142907843),(152,133307274,144813281),(160,133932274,144813281),(170,134520509,144813281),(190,135046824,144813281),(200,135546824,146276042),(232,135977858,146276042),(250,136377858,146276042),(256,136768483,146276042),(272,137136130,147359569),(274,137501093,147359569),(290,137845920,147359569),(304,138174867,147359569),(320,138487367,147359569),(340,138781484,147359569),(380,139044641,148139250),(400,139294641,148139250),(464,139510158,148780546),(500,139710158,149378059),(512,139905470,149378059),(544,140089293,149378059),(548,140271774,149925232),(578,140444784,150445806),(580,140617197,150445806),(608,140781670,150942327),(640,140937920,150942327),(646,141092718,150942327),(680,141239776,150942327),(722,141378280,150942327),(760,141509858,150942327),(800,141634858,150942327),(850,141752505,150942327),(928,141860263,150942327),(950,141965526,150942327),(986,142066945,150942327),(1000,142166945,150942327),(1024,142264601,150942327),(1088,142356512,151220306),(1096,142447752,151220306),(1102,142538496,151220306),(1156,142625001,151220306),(1160,142711207,151220306),(1216,142793443,151220306),(1250,142873443,151462647),(1280,142951568,151699678),(1292,143028967,151934872),(1306,143105536,151934872),(1360,143179065,151934872),(1370,143252057,151934872),(1444,143321309,151934872),(1450,143390274,151934872),(1520,143456063,151934872),(1600,143518563,151934872),(1682,143578016,151934872),(1700,143636839,152113830),(1856,143690718,152113830),(1900,143743349,152113830),(1972,143794058,152113830),(2000,143844058,152266097),(2048,143892886,152266097)] (fun r hr => (mem_insert.mp hr).elim (fun eq => eq ▸ (by norm_num : Nat.Prime 19)) (fun hr => core_prime r hr))
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4000 in
private theorem sample_19_23 : Sample (insert 23 (insert 19 core)) ((∏r∈(insert 23 (insert 19 core)),euler r)) := by
  apply reflected (insert 23 (insert 19 core)) 1220285400448000 147479717 153431988 _ [(2,50000000,100000000),(4,75000000,100000000),(8,87500000,121344000),(10,97500000,121344000),(16,103750000,121344000),(20,108750000,121344000),(32,111875000,129433600),(34,114816176,129433600),(38,117447754,134801302),(40,119947754,134801302),(46,122121667,134801302),(50,124121667,134801302),(58,125845804,134801302),(64,127408304,134801302),(68,128878892,137158034),(76,130194681,137158034),(80,131444681,140674907),(92,132531637,140674907),(100,133531637,140674907),(116,134393705,140674907),(128,135174955,142907843),(136,135910249,142907843),(152,136568143,144813281),(160,137193143,144813281),(170,137781378,144813281),(184,138324856,144813281),(190,138851171,144813281),(200,139351171,146276042),(230,139785953,147559166),(232,140216987,147559166),(250,140616987,147559166),(256,141007612,147559166),(272,141375259,148652197),(274,141740222,148652197),(290,142085049,148652197),(304,142413996,148652197),(320,142726496,148652197),(340,143020613,148652197),(368,143292352,149464505),(380,143555509,150255323),(400,143805509,150255323),(460,144022900,150255323),(464,144238417,150905779),(500,144438417,151511827),(512,144633729,151511827),(544,144817552,151511827),(548,145000033,152066816),(578,145173043,152594826),(580,145345456,152594826),(608,145509929,153098440),(640,145666179,153098440),(646,145820977,153098440),(680,145968035,153098440),(722,146106539,153098440),(736,146242408,153098440),(760,146373986,153098440),(782,146501863,153098440),(800,146626863,153098440),(850,146744510,153098440),(874,146858926,153098440),(920,146967621,153431988),(928,147075379,153431988),(950,147180642,153431988),(986,147282061,153431988),(1000,147382061,153431988),(1024,147479717,153431988)] (fun r hr => (mem_insert.mp hr).elim (fun eq => eq ▸ (by norm_num : Nat.Prime 23)) (fun hr => (fun r hr => (mem_insert.mp hr).elim (fun eq => eq ▸ (by norm_num : Nat.Prime 19)) (fun hr => core_prime r hr)) r hr))
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4000 in
private theorem sample_23 : Sample (insert 23 core) ((∏r∈(insert 23 core),euler r)*euler 31) := by
  apply reflected (insert 23 core) 400757214680978969600000 144154637 159987267 _ [(2,50000000,100000000),(4,75000000,100000000),(8,87500000,121344000),(10,97500000,121344000),(16,103750000,121344000),(20,108750000,132667823),(32,111875000,141512345),(34,114816176,141512345),(40,117316176,141512345),(46,119490089,141512345),(50,121490089,141512345),(58,123214226,141512345),(64,124776726,141512345),(68,126247314,143986406),(80,127497314,147678366),(92,128584270,147678366),(100,129584270,147678366),(116,130446338,147678366),(128,131227588,150022468),(136,131962882,150022468),(160,132587882,150022468),(170,133176117,150022468),(184,133719595,150022468),(200,134219595,151537847),(230,134654377,152867127),(232,135085411,152867127),(250,135485411,152867127),(256,135876036,152867127),(272,136243683,153999477),(274,136608646,153999477),(290,136953473,153999477),(320,137265973,153999477),(340,137560090,153999477),(368,137831829,154841005),(400,138081829,154841005),(460,138299220,154841005),(464,138514737,155511313),(500,138714737,156135857),(512,138910049,156135857),(544,139093872,156135857),(548,139276353,156707784),(578,139449363,157251909),(580,139621776,157251909),(640,139778026,157251909),(680,139925084,157251909),(736,140060953,157251909),(782,140188830,157251909),(800,140313830,157251909),(850,140431477,157251909),(920,140540172,157594506),(928,140647930,157594506),(986,140749349,157594506),(1000,140849349,157594506),(1024,140947005,157594506),(1058,141041522,157594506),(1088,141133433,157884736),(1096,141224673,157884736),(1150,141311629,157884736),(1156,141398134,157884736),(1160,141484340,157884736),(1250,141564340,158137757),(1280,141642465,158385234),(1306,141719034,158385234),(1334,141793996,158385234),(1360,141867525,158385234),(1370,141940517,158385234),(1450,142009482,158385234),(1472,142077416,158600725),(1564,142141354,158600725),(1600,142203854,158600725),(1682,142263307,158600725),(1700,142322130,158787534),(1840,142376477,158787534),(1856,142430356,158787534),(1972,142481065,158787534),(2000,142531065,158946481),(2048,142579893,158946481),(2116,142627151,158946481),(2176,142673106,158946481),(2192,142718726,158946481),(2300,142762204,158946481),(2312,142805456,159084098),(2320,142848559,159084098),(2500,142888559,159084098),(2560,142927621,159084098),(2612,142965905,159084098),(2668,143003386,159084098),(2720,143040150,159201158),(2722,143076887,159201158),(2740,143113383,159201158),(2890,143147985,159201158),(2900,143182467,159201158),(2944,143216434,159201158),(3128,143248403,159201158),(3200,143279653,159201158),(3364,143309379,159201158),(3400,143338790,159201158),(3680,143365963,159201158),(3712,143392902,159201158),(3910,143418477,159201158),(3944,143443831,159281930),(4000,143468831,159281930),(4096,143493245,159281930),(4232,143516874,159357241),(4250,143540403,159357241),(4352,143563380,159357241),(4384,143586190,159357241),(4600,143607929,159357241),(4624,143629555,159357241),(4640,143651106,159425960),(4658,143672574,159494442),(4930,143692857,159494442),(5000,143712857,159558266),(5120,143732388,159620618),(5224,143751530,159620618),(5290,143770433,159620618),(5336,143789173,159620618),(5440,143807555,159620618),(5444,143825923,159679281),(5480,143844171,159737580),(5750,143861562,159793161),(5780,143878863,159848472),(5800,143896104,159848472),(5888,143913087,159848472),(6250,143929087,159848472),(6256,143945071,159848472),(6302,143960938,159899218),(6400,143976563,159899218),(6530,143991876,159948207),(6670,144006868,159948207),(6728,144021731,159948207),(6800,144036436,159948207),(6850,144051034,159948207),(7250,144064827,159948207),(7360,144078413,159948207),(7424,144091882,159948207),(7820,144104669,159948207),(7888,144117346,159948207),(7946,144129930,159948207),(8000,144142430,159948207),(8192,144154637,159987267)] (fun r hr => (mem_insert.mp hr).elim (fun eq => eq ▸ (by norm_num : Nat.Prime 23)) (fun hr => core_prime r hr))
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4000 in
private theorem sample_31 : Sample (insert 31 core) ((∏r∈(insert 31 core),euler r)*euler 23) := by
  apply reflected (insert 31 core) 728029647085861606400000 142511173 153256907 _ [(2,50000000,100000000),(4,75000000,100000000),(8,87500000,121344000),(10,97500000,121344000),(16,103750000,121344000),(20,108750000,132667823),(32,111875000,132667823),(34,114816176,132667823),(40,117316176,132667823),(50,119316176,132667823),(58,121040313,132667823),(62,122653216,137090084),(64,124215716,137090084),(68,125686304,139486830),(80,126936304,143063416),(100,127936304,143063416),(116,128798372,143063416),(124,129604823,143063416),(128,130386073,145334264),(136,131121367,145334264),(160,131746367,145334264),(170,132334602,145334264),(200,132834602,146802287),(232,133265636,146802287),(248,133668861,146802287),(250,134068861,146802287),(256,134459486,146802287),(272,134827133,147889712),(274,135192096,147889712),(290,135536923,147889712),(310,135859503,147889712),(320,136172003,147889712),(340,136466120,147889712),(400,136716120,147889712),(464,136931637,148529928),(496,137133249,148529928),(500,137333249,149126434),(512,137528561,149126434),(544,137712384,149126434),(548,137894865,149672685),(578,138067875,150192382),(580,138240288,150192382),(620,138401578,150678442),(640,138557828,150678442),(680,138704886,150678442),(800,138829886,150678442),(850,138947533,150678442),(928,139055291,150678442),(986,139156710,150678442),(992,139257516,150982843),(1000,139357516,150982843),(1024,139455172,150982843),(1054,139550048,150982843),(1088,139641959,151260897),(1096,139733199,151260897),(1156,139819704,151260897),(1160,139905910,151260897),(1240,139986555,151260897),(1250,140066555,151503303),(1280,140144680,151740398),(1306,140221249,151740398),(1360,140294778,151740398),(1370,140367770,151740398),(1450,140436735,151740398),(1550,140501251,151936446),(1600,140563751,151936446),(1682,140623204,151936446),(1700,140682027,152115406),(1798,140737644,152115406),(1856,140791523,152115406),(1922,140843552,152115406),(1972,140894261,152115406),(1984,140944664,152115406),(2000,140994664,152267674),(2048,141043492,152267674),(2108,141090930,152267674),(2176,141136885,152267674),(2192,141182505,152267674),(2312,141225757,152399508),(2320,141268860,152399508),(2480,141309182,152399508),(2500,141349182,152399508),(2560,141388244,152399508),(2612,141426528,152399508),(2720,141463292,152511649),(2722,141500029,152511649),(2740,141536525,152511649),(2890,141571127,152511649),(2900,141605609,152511649),(3100,141637867,152511649),(3200,141669117,152511649),(3364,141698843,152511649),(3400,141728254,152511649),(3596,141756062,152511649),(3712,141783001,152511649),(3844,141809015,152511649),(3944,141834369,152589027),(3968,141859570,152665976),(4000,141884570,152665976),(4096,141908984,152665976),(4216,141932703,152665976),(4250,141956232,152665976),(4352,141979209,152665976),(4384,142002019,152665976),(4624,142023645,152665976),(4640,142045196,152731809),(4658,142066664,152797416),(4930,142086947,152797416),(4960,142107108,152797416),(5000,142127108,152858560),(5120,142146639,152918294),(5224,142165781,152918294),(5270,142184756,152918294),(5440,142203138,152918294),(5444,142221506,152974494),(5480,142239754,153030345),(5780,142257055,153083316),(5800,142274296,153083316),(6200,142290425,153132714),(6250,142306425,153132714),(6400,142322050,153132714),(6530,142337363,153179630),(6728,142352226,153179630),(6800,142366931,153179630),(6850,142381529,153179630),(7192,142395433,153179630),(7250,142409226,153179630),(7424,142422695,153179630),(7688,142435702,153219490),(7750,142448605,153219490),(7888,142461282,153219490),(7936,142473882,153219490),(7946,142486466,153219490),(8000,142498966,153219490),(8192,142511173,153256907)] (fun r hr => (mem_insert.mp hr).elim (fun eq => eq ▸ (by norm_num : Nat.Prime 31)) (fun hr => core_prime r hr))
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4000 in
private theorem sample_37 : Sample (insert 37 core) ((∏r∈(insert 37 core),euler r)*euler 31) := by
  apply reflected (insert 37 core) 1037120277690472985600000 141753291 159754645 _ [(2,50000000,100000000),(4,75000000,100000000),(8,87500000,121344000),(10,97500000,121344000),(16,103750000,121344000),(20,108750000,132667823),(32,111875000,141512345),(34,114816176,141512345),(40,117316176,141512345),(50,119316176,141512345),(58,121040313,141512345),(64,122602813,141512345),(68,124073401,143986406),(74,125424752,146118024),(80,126674752,149864640),(100,127674752,149864640),(116,128536820,149864640),(128,129318070,152243444),(136,130053364,152243444),(148,130729039,152243444),(160,131354039,152243444),(170,131942274,152243444),(200,132442274,153781257),(232,132873308,153781257),(250,133273308,153781257),(256,133663933,153781257),(272,134031580,154920378),(274,134396543,154920378),(290,134741370,154920378),(296,135079207,154920378),(320,135391707,154920378),(340,135685824,154920378),(370,135956094,154920378),(400,136206094,154920378),(464,136421611,155591029),(500,136621611,156215893),(512,136816923,156215893),(544,137000746,156215893),(548,137183227,156788113),(578,137356237,157332517),(580,137528650,157332517),(592,137697568,157332517),(640,137853818,157332517),(680,138000876,157332517),(740,138136011,157758893),(800,138261011,157758893),(850,138378658,157758893),(928,138486416,157758893),(986,138587835,157758893),(1000,138687835,157758893),(1024,138785491,157758893),(1088,138877402,158049426),(1096,138968642,158049426),(1156,139055147,158049426),(1160,139141353,158049426),(1184,139225812,158049426),(1250,139305812,158302711),(1258,139385303,158302711),(1280,139463428,158550447),(1306,139539997,158550447),(1360,139613526,158550447),(1370,139686518,158550447),(1450,139755483,158550447),(1480,139823050,158550447),(1600,139885550,158550447),(1682,139945003,158550447),(1700,140003826,158737197),(1850,140057880,158737197),(1856,140111759,158737197),(1972,140162468,158737197),(2000,140212468,158896094),(2048,140261296,158896094),(2146,140307894,158896094),(2176,140353849,158896094),(2192,140399469,158896094),(2312,140442721,159033667),(2320,140485824,159033667),(2368,140528053,159033667),(2500,140568053,159033667),(2516,140607798,159033667),(2560,140646860,159033667),(2612,140685144,159033667),(2720,140721908,159150690),(2722,140758645,159150690),(2738,140795168,159150690),(2740,140831664,159150690),(2890,140866266,159150690),(2900,140900748,159150690),(2960,140934531,159150690),(3200,140965781,159150690),(3364,140995507,159150690),(3400,141024918,159150690),(3700,141051945,159150690),(3712,141078884,159150690),(3944,141104238,159231437),(4000,141129238,159231437),(4096,141153652,159231437),(4250,141177181,159231437),(4292,141200480,159231437),(4352,141223457,159231437),(4384,141246267,159231437),(4624,141267893,159231437),(4640,141289444,159300101),(4658,141310912,159368529),(4736,141332026,159368529),(4930,141352309,159368529),(5000,141372309,159432302),(5032,141392181,159432302),(5120,141411712,159494605),(5224,141430854,159494605),(5440,141449236,159494605),(5444,141467604,159553222),(5476,141485865,159553222),(5480,141504113,159611475),(5780,141521414,159666724),(5800,141538655,159666724),(5920,141555546,159666724),(6250,141571546,159666724),(6290,141587444,159666724),(6400,141603069,159666724),(6530,141618382,159715642),(6728,141633245,159715642),(6800,141647950,159715642),(6850,141662548,159715642),(7250,141676341,159715642),(7400,141689854,159715642),(7424,141703323,159715642),(7888,141716000,159715642),(7946,141728584,159715642),(8000,141741084,159715642),(8192,141753291,159754645)] (fun r hr => (mem_insert.mp hr).elim (fun eq => eq ▸ (by norm_num : Nat.Prime 37)) (fun hr => core_prime r hr))
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4000 in
private theorem sample_41 : Sample (insert 41 core) ((∏r∈(insert 41 core),euler r)*euler 31) := by
  apply reflected (insert 41 core) 1273483701093999334400000 141387055 160023632 _ [(2,50000000,100000000),(4,75000000,100000000),(8,87500000,121344000),(10,97500000,121344000),(16,103750000,121344000),(20,108750000,132667823),(32,111875000,141512345),(34,114816176,141512345),(40,117316176,141512345),(50,119316176,141512345),(58,121040313,141512345),(64,122602813,141512345),(68,124073401,143986406),(80,125323401,147678366),(82,126542913,147678366),(100,127542913,147678366),(116,128404981,147678366),(128,129186231,150022468),(136,129921525,150022468),(160,130546525,150022468),(164,131156281,151874598),(170,131744516,151874598),(200,132244516,153408685),(232,132675550,153408685),(250,133075550,153408685),(256,133466175,153408685),(272,133833822,154545046),(274,134198785,154545046),(290,134543612,154545046),(320,134856112,154545046),(328,135160990,154545046),(340,135455107,154545046),(400,135705107,154545046),(410,135949009,155302620),(464,136164526,155974926),(500,136364526,156601332),(512,136559838,156601332),(544,136743661,156601332),(548,136926142,157174964),(578,137099152,157720711),(580,137271565,157720711),(640,137427815,157720711),(656,137580254,157720711),(680,137727312,157720711),(800,137852312,157720711),(820,137974263,157720711),(850,138091910,157720711),(928,138199668,157720711),(986,138301087,157720711),(1000,138401087,157720711),(1024,138498743,157720711),(1088,138590654,158011173),(1096,138681894,158011173),(1156,138768399,158011173),(1160,138854605,158011173),(1250,138934605,158264397),(1280,139012730,158512073),(1306,139089299,158512073),(1312,139165518,158512073),(1360,139239047,158512073),(1370,139312039,158512073),(1394,139383775,158512073),(1450,139452740,158512073),(1600,139515240,158512073),(1640,139576215,158512073),(1682,139635668,158512073),(1700,139694491,158698778),(1856,139748370,158698778),(1972,139799079,158698778),(2000,139849079,158857636),(2048,139897907,158857636),(2050,139946687,158857636),(2176,139992642,158857636),(2192,140038262,158857636),(2312,140081514,158995176),(2320,140124617,158995176),(2378,140166669,159129011),(2500,140206669,159129011),(2560,140245731,159129011),(2612,140284015,159129011),(2624,140322124,159129011),(2720,140358888,159246104),(2722,140395625,159246104),(2740,140432121,159246104),(2788,140467989,159246104),(2890,140502591,159246104),(2900,140537073,159246104),(3200,140568323,159246104),(3280,140598810,159246104),(3362,140628554,159340894),(3364,140658280,159340894),(3400,140687691,159340894),(3712,140714630,159340894),(3944,140739984,159421737),(4000,140764984,159421737),(4096,140789398,159421737),(4100,140813788,159499542),(4250,140837317,159499542),(4352,140860294,159499542),(4384,140883104,159499542),(4624,140904730,159499542),(4640,140926281,159568322),(4658,140947749,159636866),(4756,140968775,159636866),(4930,140989058,159636866),(5000,141009058,159700747),(5120,141028589,159763155),(5224,141047731,159763155),(5248,141066785,159763155),(5440,141085167,159763155),(5444,141103535,159821870),(5480,141121783,159880221),(5576,141139717,159880221),(5780,141157018,159935563),(5800,141174259,159935563),(6250,141190259,159935563),(6400,141205884,159935563),(6530,141221197,159984563),(6560,141236440,159984563),(6724,141251312,159984563),(6728,141266175,159984563),(6800,141280880,159984563),(6850,141295478,159984563),(6970,141309825,159984563),(7250,141323618,159984563),(7424,141337087,159984563),(7888,141349764,159984563),(7946,141362348,159984563),(8000,141374848,159984563),(8192,141387055,160023632)] (fun r hr => (mem_insert.mp hr).elim (fun eq => eq ▸ (by norm_num : Nat.Prime 41)) (fun hr => core_prime r hr))
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4000 in
private theorem sample_43 : Sample (insert 43 core) ((∏r∈(insert 43 core),euler r)*euler 29) := by
  apply reflected (insert 43 core) 140075631369589813760000 140644522 156934080 _ [(2,50000000,100000000),(4,75000000,100000000),(8,87500000,121344000),(10,97500000,121344000),(16,103750000,121344000),(20,108750000,132667823),(32,111875000,141512345),(34,114816176,141512345),(40,117316176,141512345),(50,119316176,141512345),(58,121040313,141512345),(64,122602813,141512345),(68,124073401,143986406),(80,125323401,147678366),(86,126486191,147678366),(100,127486191,147678366),(116,128348259,147678366),(128,129129509,150022468),(136,129864803,150022468),(160,130489803,150022468),(170,131078038,150022468),(172,131659433,150022468),(200,132159433,151537847),(232,132590467,151537847),(250,132990467,151537847),(256,133381092,151537847),(272,133748739,152660350),(274,134113702,152660350),(290,134458529,152660350),(320,134771029,152660350),(340,135065146,152660350),(344,135355843,152660350),(400,135605843,152660350),(430,135838401,152660350),(464,136053918,153321218),(500,136253918,153936966),(512,136449230,153936966),(544,136633053,153936966),(548,136815534,154500838),(578,136988544,155037300),(580,137160957,155037300),(640,137317207,155037300),(680,137464265,155037300),(688,137609613,155037300),(800,137734613,155037300),(850,137852260,155037300),(860,137968539,155398693),(928,138076297,155398693),(986,138177716,155398693),(1000,138277716,155398693),(1024,138375372,155398693),(1088,138467283,155684879),(1096,138558523,155684879),(1156,138645028,155684879),(1160,138731234,155684879),(1250,138811234,155934374),(1280,138889359,156178403),(1306,138965928,156178403),(1360,139039457,156178403),(1370,139112449,156178403),(1376,139185123,156178403),(1450,139254088,156178403),(1462,139322487,156178403),(1600,139384987,156178403),(1682,139444440,156178403),(1700,139503263,156362359),(1720,139561402,156362359),(1856,139615281,156362359),(1972,139665990,156362359),(2000,139715990,156518878),(2048,139764818,156518878),(2150,139811329,156518878),(2176,139857284,156518878),(2192,139902904,156518878),(2312,139946156,156654393),(2320,139989259,156654393),(2494,140029355,156654393),(2500,140069355,156654393),(2560,140108417,156654393),(2612,140146701,156654393),(2720,140183465,156769665),(2722,140220202,156769665),(2740,140256698,156769665),(2752,140293035,156769665),(2890,140327637,156769665),(2900,140362119,156769665),(2924,140396318,156769665),(3200,140427568,156769665),(3364,140457294,156769665),(3400,140486705,156769665),(3440,140515774,156769665),(3698,140542815,156854498),(3712,140569754,156854498),(3944,140595108,156934080),(4000,140620108,156934080),(4096,140644522,156934080)] (fun r hr => (mem_insert.mp hr).elim (fun eq => eq ▸ (by norm_num : Nat.Prime 43)) (fun hr => core_prime r hr))
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 4000 in
private theorem sample_47 : Sample (insert 47 core) ((∏r∈(insert 47 core),euler r)*euler 29) := by
  apply reflected (insert 47 core) 3560602852553121280000 140369437 157265653 _ [(2,50000000,100000000),(4,75000000,100000000),(8,87500000,121344000),(10,97500000,121344000),(16,103750000,121344000),(20,108750000,132667823),(32,111875000,141512345),(34,114816176,141512345),(40,117316176,141512345),(50,119316176,141512345),(58,121040313,141512345),(64,122602813,141512345),(68,124073401,143986406),(80,125323401,147678366),(94,126387230,147678366),(100,127387230,147678366),(116,128249298,147678366),(128,129030548,150022468),(136,129765842,150022468),(160,130390842,150022468),(170,130979077,150022468),(188,131510991,150022468),(200,132010991,151537847),(232,132442025,151537847),(250,132842025,151537847),(256,133232650,151537847),(272,133600297,152660350),(274,133965260,152660350),(290,134310087,152660350),(320,134622587,152660350),(340,134916704,152660350),(376,135182661,152660350),(400,135432661,152660350),(464,135648178,153321218),(470,135860943,153321218),(500,136060943,153936966),(512,136256255,153936966),(544,136440078,153936966),(548,136622559,154500838),(578,136795569,155037300),(580,136967982,155037300),(640,137124232,155037300),(680,137271290,155037300),(752,137404268,155450733),(800,137529268,155450733),(850,137646915,155450733),(928,137754673,155450733),(940,137861055,155450733),(986,137962474,155450733),(1000,138062474,155450733),(1024,138160130,155450733),(1088,138252041,155737015),(1096,138343281,155737015),(1156,138429786,155737015),(1160,138515992,155737015),(1250,138595992,155986594),(1280,138674117,156230705),(1306,138750686,156230705),(1360,138824215,156230705),(1370,138897207,156230705),(1450,138966172,156230705),(1504,139032661,156230705),(1598,139095239,156426483),(1600,139157739,156426483),(1682,139217192,156426483),(1700,139276015,156610731),(1856,139329894,156610731),(1880,139383085,156777516),(1972,139433794,156777516),(2000,139483794,156934451),(2048,139532622,156934451),(2176,139578577,156934451),(2192,139624197,156934451),(2312,139667449,157070325),(2320,139710552,157070325),(2350,139753105,157070325),(2500,139793105,157070325),(2560,139832167,157070325),(2612,139870451,157070325),(2720,139907215,157185903),(2722,139943952,157185903),(2726,139980635,157185903),(2740,140017131,157185903),(2890,140051733,157185903),(2900,140086215,157185903),(3008,140119459,157185903),(3196,140150748,157185903),(3200,140181998,157185903),(3364,140211724,157185903),(3400,140241135,157185903),(3712,140268074,157185903),(3760,140294669,157185903),(3944,140320023,157265653),(4000,140345023,157265653),(4096,140369437,157265653)] (fun r hr => (mem_insert.mp hr).elim (fun eq => eq ▸ (by norm_num : Nat.Prime 47)) (fun hr => core_prime r hr))
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem two_exterior {U : Finset ℕ} {G : ℕ → ℚ} {x y : ℕ}
    (xp : x.Prime) (yp : y.Prime) (x7 : 7≤x) (y7 : 7≤y) (xy : x<y)
    (xo : x∉core) (yo : y∉core)
    (hu : ∀ p∈U, 5≤p ∧ p.Prime ∧ p%3=1 ∧ p∉insert y (insert x core) ∧
      (p+1).primeFactors⊆insert y (insert x core))
    (g0 : ∀ p∈U, 0≤G p) (gc : ∀ p∈U, G p≤cap p)
    (go : ∀ p∈U, G p≤ordinary p) : (∏p∈U,G p) ≤ 1815/1000 := by
  let A := insert y (insert x core)
  have ha : ∀ r∈A, 2≤r := by
    intro r hr
    rcases mem_insert.mp hr with rfl|hr
    · omega
    rcases mem_insert.mp hr with rfl|hr
    · omega
    exact (by decide : ∀ v∈core,2≤v) r hr
  have ys : y∉insert x core := by simp [yo,ne_of_gt xy]
  have total : (∏r∈A,euler r) = ((∏r∈core,euler r)*euler x)*euler y := by
    dsimp only [A]
    rw [prod_insert ys,prod_insert xo]; ring
  have pos : 0≤∏r∈core,euler r := by decide +kernel
  have applyRow (B : Finset ℕ) (M : ℚ) (row : Sample B M) (inc : B⊆A)
      (hm : (∏r∈A,euler r)≤M) := from_sample row inc ha hu g0 gc go hm
  by_cases big : 53≤x
  · apply applyRow _ _ sample_base (fun p hp => mem_insert_of_mem (mem_insert_of_mem hp))
    rw [total,pow_two,←mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (euler_anti (by decide) big) pos)
      (euler_anti (by decide) (big.trans xy.le)) ((euler_one (by omega)).trans' (by norm_num))
      (mul_nonneg pos ((euler_one (by decide)).trans' (by norm_num)))
  have choices : x=7 ∨ x=11 ∨ x=13 ∨ x=19 ∨ x=23 ∨ x=31 ∨ x=37 ∨ x=41 ∨ x=43 ∨ x=47 := by
    have cl : ∀ k : Fin 53, k.val.Prime → 7≤k.val → k.val∉core → k.val=7 ∨ k.val=11 ∨ k.val=13 ∨ k.val=19 ∨ k.val=23 ∨ k.val=31 ∨ k.val=37 ∨ k.val=41 ∨ k.val=43 ∨ k.val=47 := by decide +kernel
    exact cl ⟨x,by omega⟩ xp x7 xo
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · by_cases far : 23≤y
    · apply applyRow _ _ sample_7 (by simp [A])
      dsimp only [A]; rw [prod_insert ys]
      exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left (euler_anti (by decide) far)
        (by decide +kernel : 0 ≤ ∏r∈insert 7 core,euler r))
    have choicesY : y=11 ∨ y=13 ∨ y=19 := by
      have cl : ∀ k : Fin 23, k.val.Prime → 7<k.val → k.val∉core → k.val=11 ∨ k.val=13 ∨ k.val=19 := by decide +kernel
      exact cl ⟨y,by omega⟩ yp xy yo
    rcases choicesY with rfl | rfl | rfl
    · exact applyRow _ _ sample_7_11 (by rfl) (by rfl)
    · exact applyRow _ _ sample_7_13 (by rfl) (by rfl)
    · exact applyRow _ _ sample_7_19 (by rfl) (by rfl)
  · by_cases far : 67≤y
    · apply applyRow _ _ sample_11 (by simp [A])
      dsimp only [A]; rw [prod_insert ys]
      exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left (euler_anti (by decide) far)
        (by decide +kernel : 0 ≤ ∏r∈insert 11 core,euler r))
    have choicesY : y=13 ∨ y=19 ∨ y=23 ∨ y=31 ∨ y=37 ∨ y=41 ∨ y=43 ∨ y=47 ∨ y=53 ∨ y=59 ∨ y=61 := by
      have cl : ∀ k : Fin 67, k.val.Prime → 11<k.val → k.val∉core → k.val=13 ∨ k.val=19 ∨ k.val=23 ∨ k.val=31 ∨ k.val=37 ∨ k.val=41 ∨ k.val=43 ∨ k.val=47 ∨ k.val=53 ∨ k.val=59 ∨ k.val=61 := by decide +kernel
      exact cl ⟨y,by omega⟩ yp xy yo
    rcases choicesY with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact applyRow _ _ sample_11_13 (by rfl) (by rfl)
    · exact applyRow _ _ sample_11_19 (by rfl) (by rfl)
    · exact applyRow _ _ sample_11_23 (by rfl) (by rfl)
    · exact applyRow _ _ sample_11_31 (by rfl) (by rfl)
    · exact applyRow _ _ sample_11_37 (by rfl) (by rfl)
    · exact applyRow _ _ sample_11_41 (by rfl) (by rfl)
    · exact applyRow _ _ sample_11_43 (by rfl) (by rfl)
    · exact applyRow _ _ sample_11_47 (by rfl) (by rfl)
    · exact applyRow _ _ sample_11_53 (by rfl) (by rfl)
    · exact applyRow _ _ sample_11_59 (by rfl) (by rfl)
    · exact applyRow _ _ sample_11_61 (by rfl) (by rfl)
  · by_cases far : 37≤y
    · apply applyRow _ _ sample_13 (by simp [A])
      dsimp only [A]; rw [prod_insert ys]
      exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left (euler_anti (by decide) far)
        (by decide +kernel : 0 ≤ ∏r∈insert 13 core,euler r))
    have choicesY : y=19 ∨ y=23 ∨ y=31 := by
      have cl : ∀ k : Fin 37, k.val.Prime → 13<k.val → k.val∉core → k.val=19 ∨ k.val=23 ∨ k.val=31 := by decide +kernel
      exact cl ⟨y,by omega⟩ yp xy yo
    rcases choicesY with rfl | rfl | rfl
    · exact applyRow _ _ sample_13_19 (by rfl) (by rfl)
    · exact applyRow _ _ sample_13_23 (by rfl) (by rfl)
    · exact applyRow _ _ sample_13_31 (by rfl) (by rfl)
  · by_cases far : 29≤y
    · apply applyRow _ _ sample_19 (by simp [A])
      dsimp only [A]; rw [prod_insert ys]
      exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left (euler_anti (by decide) far)
        (by decide +kernel : 0 ≤ ∏r∈insert 19 core,euler r))
    have choicesY : y=23 := by
      have cl : ∀ k : Fin 29, k.val.Prime → 19<k.val → k.val∉core → k.val=23 := by decide +kernel
      exact cl ⟨y,by omega⟩ yp xy yo
    rcases choicesY with rfl
    · exact applyRow _ _ sample_19_23 (by rfl) (by rfl)
  · have far : 31≤y := by
      by_contra! low
      exact yo ((by decide +kernel : ∀ k : Fin 31, k.val.Prime → 23<k.val → k.val∈core) ⟨y,low⟩ yp xy)
    apply applyRow _ _ sample_23 (by simp [A])
    dsimp only [A]; rw [prod_insert ys]
    exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left (euler_anti (by decide) far)
      (by decide +kernel : 0 ≤ ∏r∈insert 23 core,euler r))
  · have far : 23≤y := by omega
    apply applyRow _ _ sample_31 (by simp [A])
    dsimp only [A]; rw [prod_insert ys]
    exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left (euler_anti (by decide) far)
      (by decide +kernel : 0 ≤ ∏r∈insert 31 core,euler r))
  · have far : 31≤y := by omega
    apply applyRow _ _ sample_37 (by simp [A])
    dsimp only [A]; rw [prod_insert ys]
    exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left (euler_anti (by decide) far)
      (by decide +kernel : 0 ≤ ∏r∈insert 37 core,euler r))
  · have far : 31≤y := by omega
    apply applyRow _ _ sample_41 (by simp [A])
    dsimp only [A]; rw [prod_insert ys]
    exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left (euler_anti (by decide) far)
      (by decide +kernel : 0 ≤ ∏r∈insert 41 core,euler r))
  · have far : 29≤y := by omega
    apply applyRow _ _ sample_43 (by simp [A])
    dsimp only [A]; rw [prod_insert ys]
    exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left (euler_anti (by decide) far)
      (by decide +kernel : 0 ≤ ∏r∈insert 43 core,euler r))
  · have far : 29≤y := by omega
    apply applyRow _ _ sample_47 (by simp [A])
    dsimp only [A]; rw [prod_insert ys]
    exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left (euler_anti (by decide) far)
      (by decide +kernel : 0 ≤ ∏r∈insert 47 core,euler r))

end SmallPrimeMass


namespace SmallPrimeMass
open Finset

private def simpleSet (n : ℕ) := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
private def terminals (n : ℕ) :=
  (simpleSet n).filter (fun r => ∀ c∈simpleSet n, ¬c∣r+1)
private def lowLeaves (n : ℕ) := (terminals n).filter (fun p => p≤(simpleSet n).card)

private def escaping (n : ℕ) (S : Finset ℕ) (x y : ℕ) :=
  (lowLeaves n).filter (fun p => ∃ z∈S, z∉insert y (insert x core) ∧ z∣p+1)

private def escapeMass (n : ℕ) (S : Finset ℕ) : Prop :=
  ∀ x∈S, ∀ y∈S, x<y → x∉core → y∉core →
    (1/1000:ℚ) ≤ ∑p∈escaping n S x y, 1/((p:ℚ)+1)

theorem exterior_threshold :
    ∃ N : ℕ, ∀ (n : ℕ) (S : Finset ℕ), Erdos1052.IsUnitaryPerfect n →
      (∀ s, s∈S ↔ s.Prime ∧ s≠2 ∧ s^2∣n) → ¬3∣n →
      15≤n.factorization 2 → N≤(simpleSet n).card →
      escapeMass n S := by
  obtain ⟨N,ht⟩ := tail_gain 1000 (by decide) (Equipo2SimpleTail.simple_tail 1000 (by decide))
  refine ⟨N,?_⟩
  intro n S hn hS absent high big x hx y hy xy xo yo
  let P := simpleSet n
  let L := terminals n
  let U := lowLeaves n
  let T := L.filter (fun p => ¬p≤P.card)
  let A := insert y (insert x core)
  let w (p : ℕ) : ℚ := (p:ℚ)*(p+1)/(p^2+1)
  have least {p : ℕ} (pr : p.Prime) (p2 : p≠2) (p3 : p≠3) : 5≤p := by
    have hp := pr.two_le
    by_contra! lo
    exact (by decide : ¬Nat.Prime 4) ((show p=4 by omega) ▸ pr)
  have source (p : ℕ) (hp : p∈P) : p+1∣2*n := by
    obtain ⟨pf,p2,pe⟩ := mem_filter.mp hp
    rw [←OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn]
    have dv := dvd_prod_of_mem (fun t : ℕ => 1+t^n.factorization t) pf
    simpa only [pe,pow_one,Nat.add_comm 1 p] using dv
  have info (p : ℕ) (hp : p∈P) : p.Prime ∧ 5≤p ∧ p%3=1 := by
    obtain ⟨pf,p2,pe⟩ := mem_filter.mp hp
    have pr := Nat.prime_of_mem_primeFactors pf
    have dn := Nat.dvd_of_mem_primeFactors pf
    have zero : ¬3∣p := fun h => absent (h.trans dn)
    have p3 : p≠3 := by rintro rfl; exact zero (dvd_refl _)
    have two : ¬3∣p+1 := fun h =>
      absent ((Nat.prime_three.dvd_mul.mp (h.trans (source p hp))).resolve_left (by decide))
    exact ⟨pr,least pr p2 p3,by omega⟩
  have lp : L⊆P := filter_subset ..
  have ul : U⊆L := filter_subset ..
  have tl : T⊆L := filter_subset ..
  have sr (r : ℕ) (hr : r∈S) : r.Prime ∧ 5≤r ∧ 2≤n.factorization r := by
    obtain ⟨pr,r2,rd⟩ := (hS r).mp hr
    have d : r∣n := (dvd_pow_self _ (by decide : 2≠0)).trans rd
    exact ⟨pr,least pr r2 (fun eq => absent (eq ▸ d)),(pr.pow_dvd_iff_le_factorization hn.2.ne').mp rd⟩
  have seven (r : ℕ) (hr : r∈S) (out : r∉core) : 7≤r := by
    obtain ⟨pr,five,_⟩ := sr r hr
    have n5 : r≠5 := fun e => out (e ▸ (by decide : 5∈core))
    by_contra! h
    exact (by decide : ¬Nat.Prime 6) ((show r=6 by omega) ▸ pr)
  let W := escaping n S x y
  let V := U.filter (fun p => ¬∃ z∈S, z∉A ∧ z∣p+1)
  have vu : V⊆U := filter_subset ..
  have wu : W⊆U := filter_subset ..
  by_contra! scant
  have support (p : ℕ) (hp : p∈V) : (p+1).primeFactors⊆A := by
    intro z hz
    by_contra za
    have pr := Nat.prime_of_mem_primeFactors hz
    have dv := Nat.dvd_of_mem_primeFactors hz
    have z2 : z≠2 := fun e => za (by simp [A,e,core])
    have dn : z∣n := (pr.dvd_mul.mp (dv.trans (source p (lp (ul (vu hp)))))).resolve_left
      (fun d => z2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp d))
    have pf := Nat.mem_primeFactors.mpr ⟨pr,dn,hn.2.ne'⟩
    have pos := pr.factorization_pos_of_dvd hn.2.ne' dn
    have notone : n.factorization z≠1 := fun one =>
      (mem_filter.mp (ul (vu hp))).2 z (mem_filter.mpr ⟨pf,z2,one⟩) dv
    have sm : z∈S := (hS z).mpr ⟨pr,z2,(pr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩
    exact (mem_filter.mp hp).2 ⟨z,sm,za,dv⟩
  have outside (p : ℕ) (hp : p∈P) : p∉A := by
    intro h
    have e := (mem_filter.mp hp).2.2
    rcases mem_insert.mp h with rfl|h
    · have := (sr p hy).2.2; omega
    rcases mem_insert.mp h with rfl|h
    · have := (sr p hx).2.2; omega
    have z := (by decide : ∀ v∈core, v%3=2) p h
    have := (info p hp).2.2
    omega
  obtain ⟨G,base,edge,ord,g7,g13,g19,g37,g43,g67,g73,g103⟩ := DetailedPotential.sparse_potential
  have wp (p : ℕ) (hp : p∈P) : 0<w p := by
    have pp : 0<(p:ℚ) := by exact_mod_cast (info p hp).1.pos
    unfold w; positivity
  have gp (p : ℕ) (hp : p∈P) : 0≤G p :=
    (wp p hp).le.trans (base p (info p hp).1 (info p hp).2.1)
  have gc (p : ℕ) : G p≤cap p := by
    unfold cap
    split_ifs <;> first | subst p; assumption | exact ord p
  have hhead := two_exterior (sr x hx).1 (sr y hy).1 (seven x hx xo) (seven y hy yo) xy xo yo
    (U:=V) (G:=G) (fun p hp => ⟨(info p (lp (ul (vu hp)))).2.1,(info p (lp (ul (vu hp)))).1,
      (info p (lp (ul (vu hp)))).2.2,outside p (lp (ul (vu hp))),support p hp⟩)
    (fun p hp => gp p (lp (ul (vu hp)))) (fun p _ => gc p) (fun p _ => ord p)
  have hfar := loss W (fun p hp => (info p (lp (ul (wu hp)))).2.1)
  have coeff : (499/500:ℚ)≤1-∑p∈W,2/((p:ℚ)+1) := by
    have eq : (∑p∈W,2/((p:ℚ)+1))=2*∑p∈W,1/((p:ℚ)+1) := by
      rw [mul_sum]; apply sum_congr rfl; intro p _; ring
    change (∑p∈W,1/((p:ℚ)+1)) < 1/1000 at scant
    rw [eq]; linarith
  have wn : 0≤∏p∈W,ordinary p := prod_nonneg (fun p hp => (gp p (lp (ul (wu hp)))).trans (ord p))
  have wg : (∏p∈W,G p)≤500/499 := by
    apply (prod_le_prod (fun p hp => gp p (lp (ul (wu hp)))) (fun p _ => ord p)).trans
    have hz := (mul_le_mul_of_nonneg_right coeff wn).trans hfar
    change (∏p∈W,ordinary p)≤500/499
    linarith
  have inner : (∏p∈W,G p)*(∏p∈V,G p)=∏p∈U,G p := prod_filter_mul_prod_filter_not U _ G
  have head : (∏p∈U,G p)≤(500/499)*(1815/1000) := by
    rw [←inner]
    exact mul_le_mul wg hhead (prod_nonneg (fun p hp => gp p (lp (ul (vu hp))))) (by norm_num)
  have tail := ht P (fun p hp => (info p hp).1) big T (by
    intro p hp; exact mem_filter.mpr ⟨lp (tl hp),lt_of_not_ge (mem_filter.mp hp).2⟩)
    G (fun p hp => ⟨(info p (lp (tl hp))).2.1,gp p (lp (tl hp)),ord p⟩)
  have tailQ : (∏p∈T,G p) ≤ (1000/999:ℚ)^3 := tail.trans_eq (by norm_num)
  have paths := Equipo2Forest.forest_product P w G wp
    (fun p hp => base p (info p hp).1 (info p hp).2.1)
    (by
      intro c hc r hr s hs dr ds
      obtain ⟨cn,c2,ce⟩ := mem_filter.mp hc
      obtain ⟨rn,_,re⟩ := mem_filter.mp hr
      obtain ⟨sn,_,se⟩ := mem_filter.mp hs
      exact Equipo2External.unique_component hn cn c2 ce rn sn
        (by simpa [re,add_comm] using dr) (by simpa [se,add_comm] using ds))
    (fun c hc r hr dv => edge c r (info c hc).1 (info c hc).2.1 (info r hr).1 (info r hr).2.1 (info r hr).2.2 dv)
  change (∏p∈P,w p)≤∏p∈L,G p at paths
  have split : (∏p∈U,G p)*(∏p∈T,G p)=∏p∈L,G p := prod_filter_mul_prod_filter_not L _ G
  rw [←split] at paths
  let E := n.primeFactors.filter (fun p => p≠2 ∧ p≠3 ∧ n.factorization p≠1)
  apply AllSimpleCompensation.impossible_relaxed (E:=E) (P:=P) hn rfl rfl high (.inl absent) _
    (paths.trans (mul_le_mul head tailQ (prod_nonneg (fun p hp => gp p (lp (tl hp)))) (by norm_num)))
  apply Equipo2SquareProduct.prime_square_product
  intro p hp
  rcases mem_union.mp hp with h|h
  · obtain ⟨pn,p2,p3,_⟩ := mem_filter.mp h
    have pr := Nat.prime_of_mem_primeFactors pn
    exact ⟨pr,least pr p2 p3⟩
  · exact ⟨(info p h).1,(info p h).2.1⟩

theorem escape_witness {n : ℕ} {S : Finset ℕ} (mass : escapeMass n S)
    (x : ℕ) (hx : x∈S) (y : ℕ) (hy : y∈S) (xy : x<y) (xo : x∉core) (yo : y∉core) :
    ∃ p∈lowLeaves n, ∃ z∈S, z∉insert y (insert x core) ∧ z∣p+1 := by
  classical
  have h := mass x hx y hy xy xo yo
  by_contra! no
  have eq : escaping n S x y=∅ := eq_empty_iff_forall_notMem.mpr (by
    intro p hp
    obtain ⟨low,z,zs,zo,dv⟩ := mem_filter.mp hp
    exact no p low z zs zo dv)
  rw [eq,sum_empty] at h
  norm_num at h

end SmallPrimeMass


namespace SmallPrimeMass
open Finset

private def used (n : ℕ) (S : Finset ℕ) :=
  (S \ core).filter (fun z => ∃ p∈lowLeaves n, z∣p+1)

theorem three_used {n : ℕ} {S : Finset ℕ} (many : 50≤S.card)
    (avoid : ∀ x∈S, ∀ y∈S, x<y → x∉core → y∉core →
      ∃ p∈lowLeaves n, ∃ z∈S, z∉insert y (insert x core) ∧ z∣p+1) :
    3≤(used n S).card := by
  classical
  have cmp := Finset.card_le_card (show S∩core ⊆ core from inter_subset_right)
  have sum := Finset.card_sdiff_add_card_inter S core
  have count : 2≤(S\core).card := by
    have : core.card=9 := by decide
    omega
  by_contra! low
  obtain ⟨W,sub,sup,cw⟩ := Finset.exists_subsuperset_card_eq
    (show used n S ⊆ S\core from filter_subset ..) (show (used n S).card≤2 by omega) count
  obtain ⟨x,y,xy,rfl⟩ := Finset.card_eq_two.mp cw
  have hx := mem_sdiff.mp (sup (mem_insert_self x {y}))
  have hy := mem_sdiff.mp (sup (mem_insert_of_mem (mem_singleton_self y)))
  have get (a b : ℕ) (am : a∈S) (bm : b∈S) (ab : a<b) (ao : a∉core) (bo : b∉core) :
      ∃ z∈used n S,z≠a ∧ z≠b := by
    obtain ⟨p,pl,z,zs,no,dv⟩ := avoid a am b bm ab ao bo
    have zc : z∉core := fun h => no (mem_insert_of_mem (mem_insert_of_mem h))
    exact ⟨z,mem_filter.mpr ⟨mem_sdiff.mpr ⟨zs,zc⟩,p,pl,dv⟩,
      fun e => no (by simp [e]),
      fun e => no (by simp [e])⟩
  rcases lt_or_gt_of_ne xy with lt|gt
  · obtain ⟨z,zm,za,zb⟩ := get x y hx.1 hy.1 lt hx.2 hy.2
    simpa [za,zb] using sub zm
  · obtain ⟨z,zm,zb,za⟩ := get y x hy.1 hx.1 gt hy.2 hx.2
    simpa [za,zb] using sub zm

theorem distinct_leaves {n : ℕ} {S : Finset ℕ}
    (one : ∀p∈lowLeaves n, ((S\core).filter (fun z => z∣p+1)).card≤1) :
    (used n S).card ≤ ((lowLeaves n).filter (fun p => ∃z∈S\core,z∣p+1)).card := by
  classical
  have witness (z : ℕ) (hz : z∈used n S) := (mem_filter.mp hz).2
  choose f fm fd using witness
  let g (z : ℕ) := if hz : z∈used n S then f z hz else 0
  have target (z : ℕ) (hz : z∈used n S) : g z∈lowLeaves n := by simpa [g,hz] using fm z hz
  have dvd' (z : ℕ) (hz : z∈used n S) : z∣g z+1 := by simpa [g,hz] using fd z hz
  apply card_le_card_of_injOn g
  · intro z hz
    exact mem_filter.mpr ⟨target z hz,z,(mem_filter.mp hz).1,dvd' z hz⟩
  · intro z hz r hr eq
    by_contra ne
    have h : 1<((S\core).filter (fun i => i∣g z+1)).card := (Finset.one_lt_card).mpr
      ⟨z,mem_filter.mpr ⟨(mem_filter.mp hz).1,dvd' z hz⟩,
       r,mem_filter.mpr ⟨(mem_filter.mp hr).1,by rw [eq]; exact dvd' r hr⟩,ne⟩
    exact (not_lt_of_ge (one (g z) (target z hz))) h

end SmallPrimeMass


namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1
open Finset SmallPrimeMass

def H1 : Prop :=
  ∃ k : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    17 ∣ padicValNat 2 n → 354689 ^ 2 ∣ n →
    padicValNat 17 (padicValNat 2 n) + 1 ≤ (S.filter (fun q => q % 3 = 2)).card →
    (∀ j : ℕ, j + 1 ≤ padicValNat 17 (padicValNat 2 n) →
      ∃ q ∈ S, q % 3 = 2 ∧ 17 ^ (j + 1) ∣ q - 1 ∧ ¬ q ∣ 16 ^ (17 ^ j) + 1) →
    ¬354689 ∣ padicValNat 2 n →
    n.factorization 17 % 11084 = 5542 →
    5 ∈ S → 29 ∈ S →
    (∃ q ∈ n.primeFactors, 17 ∣ 1+q^n.factorization q ∧ 17^38 ∣ n.factorization q) → 50 ≤ S.card →
    let P := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
    let L := (P.filter (fun r => ∀c∈P, ¬c∣r+1)).filter (fun p => p≤P.card)
    let K : Finset ℕ := {2,5,17,29,137,653,1361,18257,354689}
    let E := S \ K
    (∀ x∈S, ∀ y∈S, x<y → x∉K → y∉K →
      (1/1000:ℚ)≤∑p∈L.filter (fun p => ∃ z∈S, z∉insert y (insert x K) ∧ z∣p+1),1/((p:ℚ)+1)) →
    3≤(E.filter (fun z => ∃ p∈L, z∣p+1)).card →
    (∃ p∈L, 2≤(E.filter (fun z => z∣p+1)).card) →
    (P.filter (fun p => p≤P.card)).card ≤ k

def H2 : Prop :=
  ∃ k : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → padicValNat 2 n % 2 = 0 → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    17 ∣ padicValNat 2 n → 354689 ^ 2 ∣ n →
    padicValNat 17 (padicValNat 2 n) + 1 ≤ (S.filter (fun q => q % 3 = 2)).card →
    (∀ j : ℕ, j + 1 ≤ padicValNat 17 (padicValNat 2 n) →
      ∃ q ∈ S, q % 3 = 2 ∧ 17 ^ (j + 1) ∣ q - 1 ∧ ¬ q ∣ 16 ^ (17 ^ j) + 1) →
    ¬354689 ∣ padicValNat 2 n →
    n.factorization 17 % 11084 = 5542 →
    5 ∈ S → 29 ∈ S →
    (∃ q ∈ n.primeFactors, 17 ∣ 1+q^n.factorization q ∧ 17^38 ∣ n.factorization q) → 50 ≤ S.card →
    let P := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
    let L := (P.filter (fun r => ∀c∈P, ¬c∣r+1)).filter (fun p => p≤P.card)
    let K : Finset ℕ := {2,5,17,29,137,653,1361,18257,354689}
    let E := S \ K
    (∀ x∈S, ∀ y∈S, x<y → x∉K → y∉K →
      (1/1000:ℚ)≤∑p∈L.filter (fun p => ∃ z∈S, z∉insert y (insert x K) ∧ z∣p+1),1/((p:ℚ)+1)) →
    3≤(E.filter (fun z => ∃ p∈L, z∣p+1)).card →
    3≤((L).filter (fun p => ∃z∈E,z∣p+1)).card →
    (∀ p∈L, (E.filter (fun z => z∣p+1)).card≤1) →
    (P.filter (fun p => p≤P.card)).card ≤ k

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
  classical
  rintro ⟨k,hk⟩ ⟨l,hl⟩
  obtain ⟨N,hN⟩ := exterior_threshold
  refine ⟨max N (max k l),?_⟩
  intro n hn S supp s2 bad absent ae ah sm parity seed odd cover m8 e17 d17 sq ladder stages nd v17 s5 s29 special many
  by_cases large : N≤(simpleSet n).card
  · have high : 15≤n.factorization 2 := by
      rw [Nat.factorization_def _ Nat.prime_two]
      omega
    have hm := hN n S hn supp absent high large
    have use := three_used many (escape_witness hm)
    by_cases shared : ∃ p∈lowLeaves n, 2≤((S \ core).filter (fun z => z∣p+1)).card
    · exact (hk n hn S supp s2 bad absent ae ah sm parity seed odd cover m8 e17 d17 sq ladder stages nd v17 s5 s29 special many hm use shared).trans ((le_max_left k l).trans (le_max_right ..))
    · push Not at shared
      have one : ∀ p∈lowLeaves n, ((S \ core).filter (fun z => z∣p+1)).card≤1 :=
        fun p hp => by have := shared p hp; omega
      exact (hl n hn S supp s2 bad absent ae ah sm parity seed odd cover m8 e17 d17 sq ladder stages nd v17 s5 s29 special many hm use (use.trans (distinct_leaves one)) one).trans
        ((le_max_right k l).trans (le_max_right ..))
  · exact (Finset.card_filter_le ..).trans ((le_of_not_ge large).trans (le_max_left ..))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1
