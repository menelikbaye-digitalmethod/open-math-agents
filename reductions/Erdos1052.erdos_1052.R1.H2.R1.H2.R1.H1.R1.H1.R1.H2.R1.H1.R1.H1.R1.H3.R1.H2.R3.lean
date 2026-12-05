import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1

/-!
# Two bounded repeated primes or an isolated prime of even exponent

In the thin branch the ten compulsory simple primes leave four unused odd inputs
for the remaining shifts. Below `2^24`, a finite list bounds the simple-prime
product if the only small repeated prime is 65537, 114689, 126943, or 131071.
The tail bound then contradicts unitary perfection. If the least repeated prime
has odd exponent, a second, smaller list excludes an isolated least prime.
For any isolated base, a fourteen-prime cover below `2^22` forces a simple
prime with shift `2^j*b`, where `1 ≤ j ≤ 7`.

The remaining isolated prime cannot supply the compulsory Fermat factor. A bound
on the dyadic order of `a = padicValNat 2 n` therefore bounds a second repeated
prime. In the isolated case it suffices to bound either this order or the second
prime. A finite maximum then gives the reduction to fixed pairs.

The geometric-fiber estimate, path-product estimate and bounded-products
completeness proof below adapt the merged sibling reduction
`Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1`.
The version used is commit `47de1c3c24877bb66841ce72f374270ee3683980`.
-/

-- Credit: @meteorite6
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R3

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts exists_child two_mul_le path_bound one_add_le_B B_step)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
  (setup7 smooth_recip one_sub_sum_mul_prod_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.Erdos1052C19
  (kk_bound_25000 prod_one_add_le_inv_one_sub)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
  (small_fermat_factor small_fermat_factor_class)

private theorem geom_tail (J : Finset ℕ) (m : ℕ) (lo : ∀ j ∈ J, m ≤ j) :
    ∑ j ∈ J, (1 / 2 : ℚ)^j ≤ 2 * (1 / 2 : ℚ)^m := by
  let M := J.sup id + 1
  have sub : J ⊆ Finset.Ico m M := fun j hj ↦ Finset.mem_Ico.mpr
    ⟨lo j hj, Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)⟩
  calc
    _ ≤ ∑ j ∈ Finset.Ico m M, (1 / 2 : ℚ)^j :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ ↦ by positivity)
    _ ≤ (1 / 2 : ℚ)^m / (1 - 1/2) := geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
    _ = _ := by ring

private theorem exp_eq {q u : ℕ} (h : (ordCompl[2] (q+1)) = u) :
    2^(q+1).factorization 2 * u = q+1 := by
  rw [← h]
  exact Nat.ordProj_mul_ordCompl_eq_self _ _

private theorem dyadic_fiber (L : Finset ℕ) {u X : ℕ} (u0 : 0 < u) (X0 : 0 < X)
    (shape : ∀ q ∈ L, (ordCompl[2] (q+1)) = u ∧ X < q ∧ 2 ∣ q+1) :
    ∑ q ∈ L, 1 / ((q : ℚ)+1) ≤ 2 / (X : ℚ) ∧
    ∑ q ∈ L, 1 / ((q : ℚ)+1) ≤ 1 / (u : ℚ) := by
  classical
  rcases L.eq_empty_or_nonempty with rfl | hL
  · simp [div_nonneg, Nat.cast_nonneg]
  let k := fun q : ℕ ↦ (q+1).factorization 2
  let J := L.image k
  have hJ : J.Nonempty := hL.image _
  let m := J.min' hJ
  have hm : m ∈ J := J.min'_mem _
  obtain ⟨v,hv,he⟩ := Finset.mem_image.mp hm
  have ev : 2^m*u = v+1 := he ▸ exp_eq (shape v hv).1
  have evq : (2 : ℚ)^m*u = (v : ℚ)+1 := by exact_mod_cast ev
  have vX : (X : ℚ) ≤ v+1 := by exact_mod_cast (show X ≤ v+1 by have := (shape v hv).2.1; omega)
  have m1 : 1 ≤ m := he ▸ Nat.prime_two.factorization_pos_of_dvd (by omega) (shape v hv).2.2
  have u2 : 2*u ≤ v+1 := by
    rw [← ev]
    exact Nat.mul_le_mul_right _ (show 2^1 ≤ 2^m from Nat.pow_le_pow_right (by decide) m1)
  have uq : (0 : ℚ) < u := by exact_mod_cast u0
  have Xq : (0 : ℚ) < X := by exact_mod_cast X0
  have u2q : 2*(u : ℚ) ≤ v+1 := by exact_mod_cast u2
  have inj : Set.InjOn k (↑L : Set ℕ) := by
    intro x hx y hy hxy
    have ex := exp_eq (shape x hx).1
    have ey := exp_eq (shape y hy).1
    change (x+1).factorization 2 = (y+1).factorization 2 at hxy
    rw [hxy] at ex
    omega
  have bound : ∑ q ∈ L, 1 / ((q : ℚ)+1) ≤ 2 / ((v : ℚ)+1) := by
    calc
      _ = ∑ q ∈ L, (1 / 2 : ℚ)^(k q) * (1 / (u : ℚ)) := by
        apply Finset.sum_congr rfl
        intro q hq
        have h : (2 : ℚ)^(k q)*u = (q : ℚ)+1 := by exact_mod_cast exp_eq (shape q hq).1
        rw [one_div_pow, ← h]
        ring
      _ = (∑ j ∈ J, (1 / 2 : ℚ)^j) * (1 / (u : ℚ)) := by
        rw [Finset.sum_mul, Finset.sum_image inj]
      _ ≤ (2 * (1 / 2 : ℚ)^m) * (1 / (u : ℚ)) :=
        mul_le_mul_of_nonneg_right (geom_tail J m (fun j hj ↦ J.min'_le j hj)) (by positivity)
      _ = _ := by rw [one_div_pow, ← evq]; ring
  exact ⟨bound.trans (div_le_div_of_nonneg_left (by norm_num) Xq vX),
    bound.trans ((div_le_div_iff₀ (by positivity) uq).mpr (by linarith))⟩

private theorem smooth_tail (L S D : Finset ℕ) {X : ℕ} (hX : 2 ≤ X)
    (hs : ∀ r ∈ S, r.Prime) (hD : ∀ u ∈ D, (u ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S))
    (hL : ∀ q ∈ L, X < q ∧ 2 ∣ q+1 ∧
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ q+1 → r ∈ S) :
    ∑ q ∈ L, 2 / ((q : ℚ)-1) ≤
      4 * ((D.card : ℚ)*(2 / X) +
        (∏ r ∈ S, (r : ℚ)/((r : ℚ)-1) - ∑ u ∈ D, 1/(u : ℚ))) := by
  classical
  let U := L.image (fun q => (ordCompl[2] (q+1))) ∪ D
  have dsub : D ⊆ U := Finset.subset_union_right
  have maps (q) (hq : q ∈ L) : (ordCompl[2] (q+1)) ∈ U :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ hq)
  have supp (u) (hu : u ∈ U) : (u ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S) := by
    rcases Finset.mem_union.mp hu with hu | hu
    · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hu
      have neq : q+1 ≠ 0 := by omega
      refine ⟨(Nat.ordCompl_pos 2 neq).ne', fun r hr hd ↦ ?_⟩
      exact (hL q hq).2.2 r hr (fun eq ↦ by subst r; exact Nat.not_dvd_ordCompl Nat.prime_two neq hd)
        (hd.trans (Nat.ordCompl_dvd _ _))
    · exact hD u hu
  let F := fun u : ℕ ↦ ∑ q ∈ L.filter (fun q ↦ (ordCompl[2] (q+1)) = u), 1/((q : ℚ)+1)
  have fiber (u) (hu : u ∈ U) : F u ≤ 2/(X : ℚ) ∧ F u ≤ 1/(u : ℚ) :=
    dyadic_fiber _ (Nat.pos_of_ne_zero (supp u hu).1) (by omega) (fun q hq ↦ by
      obtain ⟨hqL,he⟩ := Finset.mem_filter.mp hq
      exact ⟨he,(hL _ hqL).1,(hL _ hqL).2.1⟩)
  have small : ∑ u ∈ D, F u ≤ (D.card : ℚ)*(2 / X) := by
    simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul D F (2/(X : ℚ))
      (fun u hu ↦ (fiber u (dsub hu)).1)
  have large : ∑ u ∈ U \ D, F u ≤
      ∏ r ∈ S, (r : ℚ)/((r : ℚ)-1) - ∑ u ∈ D, 1/(u : ℚ) := by
    refine (Finset.sum_le_sum (fun u hu ↦ (fiber u (Finset.sdiff_subset hu)).2)).trans ?_
    rw [Finset.sum_sdiff_eq_sub dsub]
    exact sub_le_sub_right (smooth_recip S hs U supp) _
  have total : ∑ q ∈ L, 1/((q : ℚ)+1) ≤ (D.card : ℚ)*(2/X) +
      (∏ r ∈ S, (r : ℚ)/((r : ℚ)-1) - ∑ u ∈ D, 1/(u : ℚ)) := by
    rw [← Finset.sum_fiberwise_of_maps_to maps]
    change ∑ u ∈ U, F u ≤ _
    rw [← Finset.sum_sdiff (f := F) dsub]
    linarith
  calc
    _ ≤ ∑ q ∈ L, 4 * (1 / ((q : ℚ)+1)) := by
      refine Finset.sum_le_sum fun q hq ↦ ?_
      have hq3 : (3 : ℚ) ≤ q := by exact_mod_cast (show 3 ≤ q by have := (hL _ hq).1; omega)
      rw [mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
      linarith
    _ = 4 * ∑ q ∈ L, 1 / ((q : ℚ)+1) := (Finset.mul_sum ..).symm
    _ ≤ _ := by linarith

private theorem high_product {P S D C : Finset ℕ} {a K K' X : ℕ}
    (hX : 2 ≤ X) (hS : ∀ r ∈ S, r.Prime) (hD : ∀ u ∈ D, (u ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S))
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ S)
    (balance : (2^a+1)*K'*∏ q ∈ P,(q+1) = 2^(a+1)*K*∏ q ∈ P,q)
    (low : ∀ q ∈ P, q ≤ X → q ∈ C)
    (d : ℚ) (formula : (C.card : ℚ)*(2/X) + 4*((D.card : ℚ)*(2/X) +
      (∏ r ∈ S, (r : ℚ)/((r : ℚ)-1) - ∑ u ∈ D, 1/(u : ℚ))) ≤ d) (mass : d < 1) :
    ∏ q ∈ P.filter (fun q ↦ X < q), (1+1/(q : ℚ)) ≤
      1/(1-d) := by
  classical
  obtain ⟨closed,_,unique,_⟩ := facts hP hK balance
  obtain ⟨g,hg⟩ := exists_child S
  let H := P.filter (fun q ↦ X < q)
  let R := H.filter (fun q ↦ g q ∉ H)
  have memP {q} (hq : q ∈ H) : q ∈ P := (Finset.mem_filter.mp hq).1
  have isprime {q} (hq : q ∈ H) := hP q (memP hq)
  have nonone {q} (hq : g q ∈ H) : g q ≠ 1 := (isprime hq).1.ne_one
  have edge {q} (hq : q ∈ H) (h : g q ≠ 1) : g q ∈ P := by
    obtain ⟨hr,h2,hs⟩ := (hg q).2.2.1 h
    exact closed _ hr h2 hs _ (memP hq) (hg q).1
  have inj {q q'} (hq : q ∈ H) (hq' : q' ∈ H) (h : g q ≠ 1) (he : g q = g q') :
      q = q' := by
    obtain ⟨hr,h2,hs⟩ := (hg q).2.2.1 h
    exact unique _ hr h2 hs q (memP hq) q' (memP hq') (hg q).1 (he ▸ (hg q').1)
  have twice {q} (hq : q ∈ H) (hc : g q ∈ H) : 2*g q ≤ q+1 :=
    two_mul_le (isprime hc).1 (isprime hc).2 (isprime hq).1 (isprime hq).2 (hg q).1
  let β := fun q : ℕ ↦ ((q : ℚ)+1)/((q : ℚ)-1)
  have path : ∏ q ∈ H, (1+1/(q : ℚ)) ≤ ∏ q ∈ R, β q :=
    path_bound g β H.card H rfl (fun _ h ↦ (isprime h).1.pos)
      (fun q h hc ↦ by have := twice h hc; have := (isprime hc).1.two_le; omega)
      (fun _ h _ h' hc he ↦ inj h h' (nonone hc) he)
      (fun _ h ↦ one_add_le_B (isprime h).1.two_le)
      (fun _ h hc ↦ B_step (isprime hc).1.two_le (twice h hc))
  let w := fun q : ℕ ↦ 2/((q : ℚ)-1)
  let T := R.filter (fun q ↦ g q ≠ 1)
  let L := R.filter (fun q ↦ ¬g q ≠ 1)
  have rH {q} (h : q ∈ R) : q ∈ H := (Finset.mem_filter.mp h).1
  have size : T.card ≤ C.card := by
    apply Finset.card_le_card_of_injOn g
    · intro q h
      obtain ⟨hr,hn⟩ := Finset.mem_filter.mp h
      have hp := edge (rH hr) hn
      have out : g q ∉ H := (Finset.mem_filter.mp hr).2
      exact low _ hp (by by_contra! hlt; exact out (Finset.mem_filter.mpr ⟨hp,hlt⟩))
    · intro q h q' h' he
      exact inj (rH (Finset.mem_filter.mp h).1) (rH (Finset.mem_filter.mp h').1)
        (Finset.mem_filter.mp h).2 he
  have large {q} (hq : q ∈ R) : X < q := (Finset.mem_filter.mp (rH hq)).2
  have Xpos : (0 : ℚ) < X := by exact_mod_cast (show 0 < X by omega)
  have ws : ∑ q ∈ T, w q ≤ (C.card : ℚ)*(2/X) := by
    calc
      _ ≤ T.card • (2/(X : ℚ)) := Finset.sum_le_card_nsmul _ _ _ (fun q hq ↦ by
        have hn : X+1 ≤ q := large (Finset.mem_filter.mp hq).1
        have hh : (X : ℚ)+1 ≤ q := by exact_mod_cast hn
        exact div_le_div_of_nonneg_left (by norm_num) Xpos (by linarith))
      _ ≤ _ := by
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast size) (by positivity)
  have wl := smooth_tail L S D hX hS hD (fun q hq ↦ by
    obtain ⟨hr,he⟩ := Finset.mem_filter.mp hq
    have odd := (isprime (rH hr)).1.eq_two_or_odd.resolve_left (isprime (rH hr)).2
    exact ⟨large hr, by omega, (hg q).2.1 (not_not.mp he)⟩)
  have sumBound : ∑ q ∈ R, w q ≤ d := by
    have he := Finset.sum_filter_add_sum_filter_not R (fun q ↦ g q ≠ 1) w
    change ∑ q ∈ T, w q + ∑ q ∈ L, w q = _ at he
    change ∑ q ∈ L, w q ≤ _ at wl
    linarith
  have pos {q} (hq : q ∈ R) : (1 : ℚ) < q := by exact_mod_cast (show 1 < q by have := large hq; omega)
  have wn (q) (hq : q ∈ R) : 0 ≤ w q := div_nonneg (by norm_num) (by linarith [pos hq])
  have eq : ∏ q ∈ R, β q = ∏ q ∈ R, (1+w q) := by
    apply Finset.prod_congr rfl
    intro q hq
    dsimp [β,w]
    field_simp [ne_of_gt (sub_pos.mpr (pos hq))]
    ring
  have prod0 : 0 ≤ ∏ q ∈ R, (1+w q) :=
    Finset.prod_nonneg fun q hq ↦ by linarith [wn q hq]
  refine path.trans ?_
  rw [eq,le_div_iff₀ (by linarith : 0 < 1-d)]
  have hs := one_sub_sum_mul_prod_le R w wn
  nlinarith [mul_nonneg (sub_nonneg.mpr sumBound) prod0]

private theorem bounded_prod (E : Finset ℕ) (card : E.card ≤ 298) (f : ℕ → ℚ) (c : ℚ)
    (nonneg : 0 ≤ c) (tiny : 298*c < 1) (bound : ∀ r ∈ E, 0 ≤ f r ∧ f r ≤ c) :
    ∏ r ∈ E, (1+f r) ≤ 1/(1-298*c) := by
  have sum : ∑ r ∈ E, f r ≤ 298*c := calc
    _ ≤ E.card • c := Finset.sum_le_card_nsmul _ _ _ (fun r hr => (bound r hr).2)
    _ ≤ _ := by rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast card) nonneg
  exact (prod_one_add_le_inv_one_sub E f (fun r hr => (bound r hr).1) (sum.trans_lt tiny)).trans
    (one_div_le_one_div_of_le (by linarith) (by linarith))

private theorem single_small_base_cap {S : Finset ℕ} {b B M : ℕ} (bs : b ∈ S) (card : S.card ≤ 298)
    (large : ∀ r ∈ S, r ≠ b → B < r)
    (lower : (31653/31652 : ℚ) < ∏ r ∈ S, (1+5/(r:ℚ)))
    (posB : 0 < B) (posM : 0 < M) (room : 298*(5/(B:ℚ)) < 1)
    (numeric : (1+5/(M:ℚ))*(1/(1-298*(5/(B:ℚ)))) ≤ 31653/31652) : b < M := by
  by_contra! bbig
  have ec := (Finset.card_le_card (Finset.erase_subset b S)).trans card
  have tail := bounded_prod (S.erase b) ec (fun r => 5/(r:ℚ)) (5/(B:ℚ))
    (by positivity) room (fun r hr => ⟨by positivity,by
      have h := large r (Finset.mem_of_mem_erase hr) (Finset.ne_of_mem_erase hr)
      exact div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast posB) (by exact_mod_cast h.le)⟩)
  have head : 1 + 5/(b:ℚ) ≤ 1+5/(M:ℚ) := add_le_add_right
    (div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast posM) (by exact_mod_cast bbig)) _
  have total := mul_le_mul head tail (Finset.prod_nonneg fun r _ => by positivity) (by positivity)
  rw [Finset.mul_prod_erase S (fun r => 1+5/(r:ℚ)) bs] at total
  exact (not_le_of_gt lower) (total.trans numeric)

private theorem normalize_balance {a K K' : ℕ} {P : Finset ℕ} (kp : 0 < K)
    (pr : ∀ p ∈ P, 0 < p)
    (E : (2^a+1)*K'*∏ p ∈ P,(p+1) = 2^(a+1)*K*∏ p ∈ P,p) :
    (1+1/(2:ℚ)^a)*((K':ℚ)/K)*(∏ p ∈ P, (1+1/(p:ℚ))) = 2 := by
  have Kq : (0:ℚ) < K := by exact_mod_cast kp
  have pp : 0 < ∏ p ∈ P, (p:ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast pr p hp
  have eq : (∏ p ∈ P, (1+1/(p:ℚ))) = (∏ p ∈ P,((p:ℚ)+1))/∏ p ∈ P,(p:ℚ) := by
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have : (0:ℚ) < p := by exact_mod_cast pr p hp
    field_simp
  have e := congrArg (Nat.cast : ℕ → ℚ) E
  push_cast at e
  rw [pow_succ] at e
  rw [eq]
  field_simp
  linarith

/-- After removing the one small base, the rest of the Euler product depends only
on the common lower cutoff and the maximum number of bases. -/
private theorem euler_cap {S : Finset ℕ} {b B : ℕ} (bs : b ∈ S) (blo : 25000 ≤ b)
    (card : S.card ≤ 298) (large : ∀ r ∈ S, r ≠ b → B < r) (pos : 0 < B)
    (tiny : 298*(1/(B:ℚ)) < 1) :
    ∏ r ∈ S, ((r:ℚ)/(r-1)) ≤ 1 + 1/(b:ℚ) + 1/(25000*24999)
      + 25000/24999*(1/(1-298*(1/(B:ℚ)))-1) := by
  have bq : (25000:ℚ) ≤ b := by exact_mod_cast blo
  have den : 0 < (b:ℚ)-1 := by linarith
  have posB : 0 < (B:ℚ) := by exact_mod_cast pos
  have correction : 1/((b:ℚ)*((b:ℚ)-1)) ≤ 1/(25000*24999) :=
    one_div_le_one_div_of_le (by norm_num)
      (mul_le_mul bq (by linarith) (by norm_num) (by positivity))
  have head : (b:ℚ)/(b-1) = 1+1/(b:ℚ)+1/((b:ℚ)*(b-1)) := by
    field_simp [den.ne',ne_of_gt (by linarith : 0 < (b:ℚ))]
    ring
  have maxhead : (b:ℚ)/(b-1) ≤ 25000/24999 := by
    rw [div_le_div_iff₀ den (by norm_num)]; linarith
  have ec := (Finset.card_le_card (Finset.erase_subset b S)).trans card
  have denr (r) (hr : r ∈ S.erase b) : (B:ℚ) ≤ (r:ℚ)-1 := by
    obtain ⟨ne,rs⟩ := Finset.mem_erase.mp hr
    have bigger : (B:ℚ)+1 ≤ r := by exact_mod_cast large r rs ne
    linarith
  have bound := bounded_prod (S.erase b) ec (fun r => 1/((r:ℚ)-1)) (1/(B:ℚ))
    (by positivity) tiny (fun r hr =>
      ⟨one_div_nonneg.mpr (posB.le.trans (denr r hr)),one_div_le_one_div_of_le posB (denr r hr)⟩)
  have tail : ∏ r ∈ S.erase b, ((r:ℚ)/(r-1)) ≤ 1/(1-298*(1/(B:ℚ))) := by
    convert bound using 1
    apply Finset.prod_congr rfl
    intro r hr
    have dr := posB.trans_le (denr r hr)
    field_simp
    ring
  have inv : (1:ℚ) ≤ 1/(1-298*(1/(B:ℚ))) := by
    rw [le_div_iff₀ (by linarith),one_mul]
    have nonneg : (0:ℚ) ≤ 298*(1/(B:ℚ)) := by positivity
    linarith
  rw [← Finset.mul_prod_erase S (fun r => (r:ℚ)/(r-1)) bs]
  have waste := mul_le_mul_of_nonneg_right maxhead (sub_nonneg.mpr inv)
  have upper := mul_le_mul_of_nonneg_left tail (div_nonneg (Nat.cast_nonneg b) den.le)
  linarith

/-- A finite cover for all the simple primes up to `X`, together with an
explicit strict numerical gap, excludes an isolated base above cutoff `B`
for the other repeated primes. -/
private theorem cover_impossible {n b B X : ℕ} {S C : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (mem : ∀ t, t ∈ S ↔ t.Prime ∧ t ≠ 2 ∧ t^2 ∣ n)
    (a48 : 48 ≤ padicValNat 2 n) (floor : ∀ t ∈ S, 25000 ≤ t) (card : S.card ≤ 298)
    (thin : ∏ z ∈ S, (1+5/(z:ℚ)) ≤ 5001/5000) (bs : b ∈ S)
    (large : ∀ t ∈ S, t ≠ b → B < t) (posB : 0 < B) (posX : 2 ≤ X)
    (tiny : 298*(1/(B:ℚ)) < 1) (err : ℚ) (room : err < 1)
    (numeric : ((C.card:ℚ)+8)*(2/X) + 4*(1/(25000*24999)
      + 25000/24999*(1/(1-298*(1/(B:ℚ)))-1)) ≤ err)
    (gap : (1+1/(2:ℚ)^48)*(1+1/(125000*5000))*
      ((∏ p ∈ C, (1+1/(p:ℚ)))*(1/(1-err))) < 2)
    (cover : ∀ p, p.Prime → p ≠ 2 → p ∣ n → p ∉ S → p ≤ X → p ∈ C) : False := by
  let D : Finset ℕ := {1,b}
  let abundance (P : Finset ℕ) : ℚ := ∏ p ∈ P, (1+1/(p:ℚ))
  obtain ⟨K,K',P,hP,hK,_,ratio,E,pm⟩ := setup7 hn mem
    (dvd_of_one_le_padicValNat ((by decide : 1 ≤ 48).trans a48))
  have low (r) (hr : r ∈ P) (rx : r ≤ X) : r ∈ C := by
    obtain ⟨pr,ne,dv,ns⟩ := (pm r).mp hr
    exact cover r pr ne dv ns rx
  have blo := floor b bs
  have bp := ((mem b).mp bs).1
  have dne : 1 ≠ b := by omega
  have ds : (∑ u ∈ D, 1/(u:ℚ)) = 1+1/(b:ℚ) := by
    rw [show D = {1,b} by rfl, Finset.sum_pair dne]; norm_num
  have supp (u) (hu : u ∈ D) : u ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S := by
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact ⟨one_ne_zero,fun _ pr dv => False.elim (pr.not_dvd_one dv)⟩
    · rw [Finset.mem_singleton.mp hu]
      exact ⟨bp.ne_zero,fun r pr dv => ((Nat.prime_dvd_prime_iff_eq pr bp).mp dv) ▸ bs⟩
  have high : abundance (P.filter (fun r => X < r)) ≤ 1/(1-err) := by
    apply high_product posX (fun r hr => ((mem r).mp hr).1) supp hP hK E low err ?_ room
    rw [show D.card = 2 from Finset.card_pair dne,ds]
    norm_num only [Nat.cast_ofNat]
    have eu := euler_cap bs blo card large posB tiny
    linarith
  have lowprod : abundance (P.filter (fun r => r ≤ X)) ≤ abundance C :=
    Finset.prod_le_prod_of_subset_of_one_le (fun r hr =>
      low r (Finset.mem_filter.mp hr).1 (Finset.mem_filter.mp hr).2)
      (fun r _ => by positivity) (fun r _ _ => by simp only [le_add_iff_nonneg_right]; positivity)
  have split : abundance (P.filter (fun r => r ≤ X)) * abundance (P.filter (fun r => X < r)) =
      abundance P := by
    simpa only [abundance,not_le] using Finset.prod_filter_mul_prod_filter_not P (fun r => r ≤ X)
      (fun r : ℕ => 1+1/(r:ℚ))
  have ann (U : Finset ℕ) : 0 ≤ abundance U := Finset.prod_nonneg fun r _ => by positivity
  have product := mul_le_mul lowprod high (ann _) (ann _)
  rw [split] at product
  have coeff := ratio.trans (kk_bound_25000 floor thin)
  have binary : 1+1/(2:ℚ)^padicValNat 2 n ≤ 1+1/(2:ℚ)^48 :=
    add_le_add_right (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) a48)) _
  have factor := mul_le_mul binary coeff (by positivity) (by norm_num)
  have total := mul_le_mul factor product (ann P) (by norm_num)
  have kp : 0 < K := Nat.pos_of_ne_zero (fun eq =>
    ((mem 2).mp (hK 2 Nat.prime_two (eq ▸ dvd_zero 2))).2.1 rfl)
  rw [normalize_balance kp (fun p hp => (hP p hp).1.pos) E] at total
  exact (not_le_of_gt gap) total


set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem shift_pools {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (mem : ∀ t, t ∈ S ↔ t.Prime ∧ t ≠ 2 ∧ t^2 ∣ n)
    (a48 : 48 ≤ padicValNat 2 n) (floor : ∀ t ∈ S, 25000 ≤ t)
    (required : ∀ r ∈ [3,5,7,19,31,223,607,3967,8191,16381], r ∣ n)
    (small : ∀ r : ℕ, r.Prime → r ∣ n → ¬r^2 ∣ n → r < 68378 →
      r=2 ∨ r=3 ∨ r=5 ∨ r=7 ∨ r=19 ∨ r=31 ∨ r=223 ∨ r=607 ∨ r=3967 ∨ r=8191 ∨ r=16381)
    (f126 : 126943 ∣ n → 126943^2 ∣ n) (f131 : 131071 ∣ n → 131071^2 ∣ n) :
    (∀ b ∈ [65537,114689,126943,131071], (∀ t ∈ S, t ≤ 2^29 → t=b) →
      ∀ r, r.Prime → r ≠ 2 → r ∣ n → r ∉ S → r ≤ 2^24 →
        r ∈ [3,5,7,19,31,223,607,3967,8191,16381,262147,524287,1048573,1769281,2031103,4194271,7077127,14154247,16248703,16248823,16777183]) ∧
    (∀ b ∈ S, (∀ t ∈ S, b ≤ t) → b ≤ 180000 → Odd (n.factorization b) → b=126943 ∨ b=131071) ∧
    (∀ b ∈ S, (∀ r ∈ S, r ≠ b → 2^46 < r) → (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬p^2 ∣ n ∧ 68378 ≤ p ∧ p ≤ 2^22 ∧ p%3=1 ∧
      ∃ j, 1 ≤ j ∧ j ≤ 7 ∧ p+1 = 2^j*b) ∨
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ n → r ∉ S → r ≤ 2^22 → r ∈ [3,5,7,19,31,223,607,3967,8191,16381,524287,1048573,1769281,2031103]) := by
  let products (V : ℕ) (G : List (ℕ × ℕ)) : List ℕ :=
    G.foldr (fun re smaller =>
      (List.range (re.2+1)).flatMap fun k =>
        (smaller.map (fun u => re.1^k*u)).filter (fun t => t ≤ V)) [1]
  have products_complete (V : ℕ) (G : List (ℕ × ℕ)) {t : ℕ} (ht : 0 < t) (small : t ≤ V)
      (allowed : ∀ f : ℕ, f.Prime → f ∣ t → ∃ e, (f,e) ∈ G ∧ t.factorization f ≤ e) :
      t ∈ products V G := by
    induction G generalizing t with
    | nil =>
      by_cases he : t = 1
      · simp [he,products]
      · obtain ⟨_,im,_⟩ := allowed t.minFac (Nat.minFac_prime he) (Nat.minFac_dvd _)
        simp at im
    | cons head rest ih =>
      obtain ⟨r,e⟩ := head
      by_cases useHead : r.Prime ∧ r ∣ t ∧ t.factorization r ≤ e
      · obtain ⟨pr,dv,le⟩ := useHead
        let u := t / r^t.factorization r
        have up : 0 < u := Nat.ordCompl_pos r ht.ne'
        have du : u ∣ t := Nat.ordCompl_dvd _ _
        have recombine : r^t.factorization r * u = t := Nat.ordProj_mul_ordCompl_eq_self _ _
        have inside : u ∈ products V rest := by
          apply ih up ((Nat.le_of_dvd ht du).trans small)
          intro f pf fd
          have ne : f ≠ r := fun h ↦ by subst f; exact Nat.not_dvd_ordCompl pr ht.ne' fd
          obtain ⟨a,mem,cap⟩ := allowed f pf (fd.trans du)
          refine ⟨a,?_,(Nat.factorization_le_iff_dvd up.ne' ht.ne').mpr du f |>.trans cap⟩
          rcases List.mem_cons.mp mem with h | h
          · exact (ne (congrArg Prod.fst h)).elim
          · exact h
        apply List.mem_flatMap.mpr
        refine ⟨t.factorization r,List.mem_range.mpr (by omega),List.mem_filter.mpr ⟨?_,by simpa using small⟩⟩
        exact List.mem_map.mpr ⟨u,inside,recombine⟩
      · have inside : t ∈ products V rest := by
          apply ih ht small
          intro f pf fd
          obtain ⟨a,mem,cap⟩ := allowed f pf fd
          rcases List.mem_cons.mp mem with he | he
          · cases he
            exact (useHead ⟨pf,fd,cap⟩).elim
          · exact ⟨a,he,cap⟩
        apply List.mem_flatMap.mpr
        refine ⟨0,List.mem_range.mpr (by omega),List.mem_filter.mpr ⟨?_,by simpa using small⟩⟩
        exact List.mem_map.mpr ⟨t,inside,by simp⟩
  let ten : List ℕ := [3,5,7,19,31,223,607,3967,8191,16381]
  let spent : List ℕ := [3,5,7,19,31,8191]
  let special : List ℕ := [65537,114689,126943,131071]
  let pool : List ℕ := ten ++ [262147,524287,1048573,1769281,2031103,4194271,
    7077127,14154247,16248703,16248823,16777183]
  let oddPool : List ℕ := ten ++ [126943,131071]
  let generators (h : ℕ) (rep c : List ℕ) : List (ℕ × ℕ) :=
    (2,h) :: ((rep ++ c.filter (fun r => r ∉ spent)).map (fun r => (r,1)))
  let wheel : ℕ := 20570786651593867992117815 * 181

  have trial {r : ℕ} (pr : r.Prime) (rlo : 25000 ≤ r) : r.gcd wheel = 1 := by
    change r.Coprime wheel
    apply pr.coprime_iff_not_dvd.mpr
    have h : wheel ∣ (Nat.factorial 2017) := by decide +kernel
    exact fun d => (not_le_of_gt (show 2017 < r by omega)) ((pr.dvd_factorial).mp (d.trans h))

  let candidate (lo : ℕ) (skip : List ℕ) (r : ℕ) : Bool :=
    lo ≤ r && r%2 == 1 && r%3 == 1 && !(skip.contains r) && r.gcd wheel == 1

  have finite_pool :
      (products (2^24+1) (generators 24 special pool)).all
        (fun k => !(candidate 68378 [126943,131071] (k-1)) || pool.contains (k-1)) = true := by
    decide +kernel

  have finite_odd :
      (products 180001 (generators 17 [] oddPool)).all
        (fun k => !(candidate 25000 [] (k-1)) || oddPool.contains (k-1)) = true := by
    decide +kernel

  let Simple (n : ℕ) (S : Finset ℕ) (r : ℕ) : Prop :=
    r.Prime ∧ r ≠ 2 ∧ r ∣ n ∧ r ∉ S

  let Supplier (n r : ℕ) : Prop :=
    r.Prime ∧ r ≠ 2 ∧ r ∣ n ∧ Odd (n.factorization r)

  have simple_supplies {n r : ℕ} {S : Finset ℕ} (hn : n ≠ 0)
      (mem : ∀ t, t ∈ S ↔ t.Prime ∧ t ≠ 2 ∧ t^2 ∣ n)
      (s : Simple n S r) : Supplier n r := by
    obtain ⟨pr,ne,dv,ns⟩ := s
    have pos := pr.factorization_pos_of_dvd hn dv
    have h : ¬2 ≤ n.factorization r := fun le =>
      ns ((mem r).mpr ⟨pr,ne,(pr.pow_dvd_iff_le_factorization hn).mpr le⟩)
    refine ⟨pr,ne,dv,?_⟩
    rw [show n.factorization r = 1 by omega]
    decide

  have shift_component {n r : ℕ} (h : Supplier n r) :
      r+1 ∣ 1+r^n.factorization r := by
    simpa only [one_pow, add_comm] using h.2.2.2.nat_add_dvd_pow_add_pow r 1

  have shift_dvd {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h : Supplier n r) :
      r+1 ∣ 2*n := by
    rw [← prod_eq_two_mul hn]
    exact (shift_component h).trans (Finset.dvd_prod_of_mem (fun t => 1+t^n.factorization t)
      (Nat.mem_primeFactors.mpr ⟨h.1,h.2.2.1,hn.2.ne'⟩))

  have distinct_shifts {n r m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
      (hr : Supplier n r) (hm : Supplier n m) (ne : r ≠ m) : (r+1)*(m+1) ∣ 2*n := by
    let f (t : ℕ) := 1+t^n.factorization t
    have sub : ({r,m} : Finset ℕ) ⊆ n.primeFactors :=
      Finset.insert_subset_iff.mpr ⟨Nat.mem_primeFactors.mpr ⟨hr.1,hr.2.2.1,hn.2.ne'⟩,
        Finset.singleton_subset_iff.mpr (Nat.mem_primeFactors.mpr ⟨hm.1,hm.2.2.1,hn.2.ne'⟩)⟩
    have pair := Finset.prod_dvd_prod_of_subset _ _ f sub
    rw [Finset.prod_pair ne] at pair
    rw [← prod_eq_two_mul hn]
    exact (mul_dvd_mul (shift_component hr) (shift_component hm)).trans pair

  have spent_sources {n : ℕ} (ht : ∀ m ∈ ten, Supplier n m) {t : ℕ} (hts : t ∈ spent) :
      ∃ m ∈ ten, Supplier n m ∧ t ∣ m+1 := by
    have witness : ∀ t ∈ spent, ∃ m ∈ ten, t ∣ m+1 := by decide +kernel
    obtain ⟨m,hm,dv⟩ := witness t hts
    exact ⟨m,hm,ht m hm,dv⟩

  have shift_cover {n X h lo : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
      (mem : ∀ t, t ∈ S ↔ t.Prime ∧ t ≠ 2 ∧ t^2 ∣ n)
      (tenIn : ∀ m ∈ ten, Supplier n m)
      (floor : ∀ t ∈ S, 25000 ≤ t)
      (T : ℕ → Prop) (inc : ∀ r, Simple n S r → T r) (supplies : ∀ r, T r → Supplier n r)
      (rep c skip : List ℕ) (base : ∀ m ∈ ten, m ∈ c) (height : X+1 < 2^(h+1))
      (kernel : ∀ r, T r → r ≤ X → ∀ t ∈ S, t ∣ r+1 → t ∈ rep ∧ X+1 < t^2)
      (necessary : ∀ r, T r → r ≤ X → r ∉ c → 25000 ≤ r ∧ lo ≤ r ∧ r ∉ skip)
      (cert : (products (X+1) (generators h rep c)).all
        (fun k => !(candidate lo skip (k-1)) || c.contains (k-1)) = true) :
      ∀ r, T r → r ≤ X → r ∈ c := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro hr rx
      by_contra nc
      obtain ⟨rlo,rlo',rskip⟩ := necessary r hr rx nc
      have sr := supplies r hr
      have nr (m) (hm : m ∈ ten) : r ≠ m := fun eq => nc (eq ▸ base m hm)
      have cop {t : ℕ} (pr : t.Prime) (ne : t ≠ 2) : t.Coprime 2 :=
        (Nat.coprime_primes pr Nat.prime_two).mpr ne
      have square {t : ℕ} (pr : t.Prime) (ne : t ≠ 2) (ns : t ∉ S) : ¬t^2 ∣ 2*n :=
        fun d => ns ((mem t).mpr ⟨pr,ne,((cop pr ne).pow_left 2).dvd_of_dvd_mul_left d⟩)
      have unspent {t : ℕ} (pr : t.Prime) (ne : t ≠ 2) (ns : t ∉ S) (d : t ∣ r+1) : t ∉ spent := by
        intro was
        obtain ⟨m,hm,sm,other⟩ := spent_sources tenIn was
        have both := (mul_dvd_mul d other).trans (distinct_shifts hn sr sm (nr m hm))
        exact square pr ne ns (by simpa [pow_two] using both)
      have prodMem : r+1 ∈ products (X+1) (generators h rep c) := by
        apply products_complete _ _ (by omega) (by omega)
        intro t pr dv
        by_cases two : t = 2
        · subst t
          refine ⟨h,List.mem_cons_self,?_⟩
          by_contra! large
          have le := Nat.le_of_dvd (Nat.succ_pos r) (Nat.ordProj_dvd (r+1) 2)
          have pow := Nat.pow_le_pow_right (n:=2) (by decide) large
          omega
        · have leOne (nd : ¬ t^2 ∣ r+1) : (r+1).factorization t ≤ 1 := by
            by_contra! big
            exact nd ((pr.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mpr big)
          by_cases ts : t ∈ S
          · obtain ⟨listed,tooBig⟩ := kernel r hr rx t ts dv
            refine ⟨1,List.mem_cons_of_mem _ (List.mem_map.mpr
              ⟨t,List.mem_append_left _ listed,rfl⟩),leOne (fun d => ?_)⟩
            have := Nat.le_of_dvd (Nat.succ_pos r) d
            omega
          · have tn := (cop pr two).dvd_of_dvd_mul_left (dv.trans (shift_dvd hn sr))
            have twice := two_mul_le pr two sr.1 sr.2.1 dv
            have tl : t < r := by have := pr.two_le; omega
            have listed := ih t tl (inc t ⟨pr,two,tn,ts⟩) (tl.le.trans rx)
            refine ⟨1,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨t,List.mem_append_right _
              (List.mem_filter.mpr ⟨listed,by simpa using unspent pr two ts dv⟩),rfl⟩),
              leOne (fun d => square pr two ts (d.trans (shift_dvd hn sr)))⟩
      have notThree : 3 ∉ S := by intro hm; have := floor 3 hm; omega
      have mod3 : r%3=1 := by
        have a : ¬3 ∣ r+1 := fun d => unspent Nat.prime_three (by decide) notThree d (by decide)
        have b : ¬3 ∣ r := fun d => (show 3 ≠ r by omega) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three sr.1).mp d)
        omega
      have odd := sr.1.eq_two_or_odd.resolve_left sr.2.1
      have eligible : candidate lo skip r = true := by
        simp [candidate,rlo',rskip,mod3,odd,trial sr.1 rlo]
      have ans := List.all_eq_true.mp cert (r+1) prodMem
      simp [eligible,nc] at ans

  have four_cover {n b : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
      (mem : ∀ t, t ∈ S ↔ t.Prime ∧ t ≠ 2 ∧ t^2 ∣ n)
      (tenIn : ∀ m ∈ ten, Supplier n m) (floor : ∀ t ∈ S, 25000 ≤ t)
      (bs : b ∈ special) (only : ∀ t ∈ S, t ≤ 2^29 → t=b)
      (small : ∀ r, Simple n S r → r < 68378 → r ∈ ten)
      (notSimple : ∀ r ∈ [126943,131071], ¬Simple n S r) :
      ∀ r, Simple n S r → r ≤ 2^24 → r ∈ pool := by
    apply shift_cover hn mem tenIn floor (Simple n S) (fun _ h => h)
      (fun _ h => simple_supplies hn.2.ne' mem h) special pool [126943,131071]
      (fun _ h => List.mem_append_left _ h) (by decide) ?_ ?_ finite_pool
    · intro r _ rx t ts dv
      have tr := Nat.le_of_dvd (Nat.succ_pos r) dv
      have eq := only t ts (by omega)
      rw [eq]
      exact ⟨bs,(by decide +kernel : ∀ z ∈ special, 2^24+1 < z^2) b bs⟩
    · intro r hr _ nc
      have lo : 68378 ≤ r := by by_contra! lt; exact nc (List.mem_append_left _ (small r hr lt))
      exact ⟨by omega,lo,fun listed => notSimple r listed hr⟩

  have odd_least_choices {n b : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
      (mem : ∀ t, t ∈ S ↔ t.Prime ∧ t ≠ 2 ∧ t^2 ∣ n)
      (tenIn : ∀ m ∈ ten, Supplier n m) (floor : ∀ t ∈ S, 25000 ≤ t)
      (small : ∀ r, Simple n S r → r < 68378 → r ∈ ten)
      (bs : b ∈ S) (least : ∀ t ∈ S, b ≤ t) (bound : b ≤ 180000)
      (odd : Odd (n.factorization b)) : b=126943 ∨ b=131071 := by
    have data := (mem b).mp bs
    have sb : Supplier n b := ⟨data.1,data.2.1,(dvd_pow_self _ (by decide : 2≠0)).trans data.2.2,odd⟩
    let T := fun r => Simple n S r ∨ r=b
    have sup (r) (hr : T r) : Supplier n r := hr.elim (simple_supplies hn.2.ne' mem) (fun eq => eq ▸ sb)
    have bb := floor b bs
    -- The certificate also lists products up to 180001; use its larger range while
    -- restricting the induction to suppliers at most b.
    have eval : ∀ r, T r → r ≤ b → r ∈ oddPool := by
      apply shift_cover (lo:=25000) (h:=17) hn mem tenIn floor T (fun _ hr => Or.inl hr) sup
        [] oddPool [] (fun _ h => List.mem_append_left _ h) (by omega) ?_ ?_ ?_
      · intro r hr rb t ts dv
        have twice := two_mul_le ((mem t).mp ts).1 ((mem t).mp ts).2.1 (sup r hr).1 (sup r hr).2.1 dv
        have := least t ts
        omega
      · intro r hr _ nc
        have ge : 25000 ≤ r := by
          rcases hr with simp | rfl
          · by_contra! lt
            exact nc (List.mem_append_left _ (small r simp (by omega)))
          · exact bb
        exact ⟨ge,ge,by simp⟩
      · -- Enlarge the product cutoff in the finite certificate.
        apply List.all_eq_true.mpr
        intro k hk
        exact List.all_eq_true.mp finite_odd k (by
          have mono {v w : ℕ} (vw : v ≤ w) (G : List (ℕ × ℕ)) :
              ∀ k ∈ products v G, k ∈ products w G := by
            induction G with
            | nil => simp [products]
            | cons head rest ih =>
              obtain ⟨p,e⟩ := head
              intro k mem
              obtain ⟨i,hi,hi'⟩ := List.mem_flatMap.mp mem
              obtain ⟨hm,hv⟩ := List.mem_filter.mp hi'
              obtain ⟨u,hu,eq⟩ := List.mem_map.mp hm
              apply List.mem_flatMap.mpr
              exact ⟨i,hi,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨u,ih u hu,eq⟩,
                by simpa using (show k ≤ w from (of_decide_eq_true hv).trans vw)⟩⟩
          exact mono (by omega) _ k hk)
    have out := eval b (Or.inr rfl) le_rfl
    have nt : b ∉ ten := fun h => absurd ((by decide : ∀ z ∈ ten, z < 25000) b h) (not_lt.mpr bb)
    simpa [oddPool,nt] using out
  have supplier_shape {n b p : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
      (mem : ∀ t, t ∈ S ↔ t.Prime ∧ t ≠ 2 ∧ t^2 ∣ n)
      (a48 : 48 ≤ padicValNat 2 n) (floor : ∀ t ∈ S, 25000 ≤ t)
      (tenIn : ∀ m ∈ ten, Supplier n m)
      (small : ∀ r, Simple n S r → r < 68378 → r ∈ ten)
      (bs : b ∈ S) (ps : Simple n S p) (px : p ≤ 2^22) (edge : b ∣ p+1) :
      68378 ≤ p ∧ p%3=1 ∧ ∃ j, 1 ≤ j ∧ j ≤ 7 ∧ p+1 = 2^j*b := by
    obtain ⟨K,K',P,pr,ker,_,_,bal,pm⟩ := setup7 hn mem
      (dvd_of_one_le_padicValNat ((by decide : 1 ≤ 48).trans a48))
    obtain ⟨closed,_,unique,_⟩ := facts pr ker bal
    have pp := (pm p).mpr ps
    obtain ⟨bp,b2,_⟩ := (mem b).mp bs
    have blo := floor b bs
    have plow : 25000 ≤ p := by
      have d := two_mul_le bp b2 ps.1 ps.2.1 edge
      omega
    have pcut : 68378 ≤ p := by
      by_contra! short
      exact (not_lt_of_ge plow) ((by decide : ∀ z ∈ ten, z < 25000) p (small p ps short))
    have residue : p % 3 = 1 := by
      have five := tenIn 5 (by decide)
      have fiveOut : 5 ∉ S := fun h => (by have := floor 5 h; omega)
      have threeOut : 3 ∉ S := fun h => (by have := floor 3 h; omega)
      have fiveP := (pm 5).mpr ⟨five.1,five.2.1,five.2.2.1,fiveOut⟩
      have nd : ¬3 ∣ p+1 := fun dv => (by
        have eq := unique 3 Nat.prime_three (by decide) threeOut p pp 5 fiveP dv (by decide)
        omega)
      have np : ¬3 ∣ p := fun dv => (by
        have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three ps.1).mp dv
        omega)
      omega
    obtain ⟨u,hu⟩ := edge
    have up : 0 < u := Nat.pos_of_ne_zero (fun z => by simp [z] at hu)
    have ub : u ≤ 167 := by
      by_contra! bad
      have product := Nat.mul_le_mul blo (show 168 ≤ u from bad)
      clear * - product px hu; omega
    have ue : 2 ∣ u := by
      have po := ps.1.eq_two_or_odd.resolve_left ps.2.1
      have evenShift : 2 ∣ p+1 := by omega
      rw [hu] at evenShift
      exact (Nat.prime_two.dvd_mul.mp evenShift).resolve_left (bp.odd_of_ne_two b2).not_two_dvd_nat
    obtain ⟨j,v,odd,hv⟩ := Nat.exists_eq_two_pow_mul_odd up.ne'
    have v1 : v=1 := by
      by_contra nv
      let t := v.minFac
      have tp : t.Prime := Nat.minFac_prime nv
      have tv : t ∣ v := Nat.minFac_dvd _
      have tu : t ∣ u := tv.trans ⟨2^j,by rw [hv,mul_comm]⟩
      have t2 : t ≠ 2 := fun eq => odd.not_two_dvd_nat (eq ▸ tv)
      have tpShift := tu.trans (show u ∣ p+1 from ⟨b,by rw [hu,mul_comm]⟩)
      have tl := (Nat.le_of_dvd up tu).trans ub
      have ts : t ∉ S := fun h => (by have := floor t h; omega)
      have tm := closed t tp t2 ts p pp tpShift
      have sm : Simple n S t := (pm t).mp tm
      have atom := small t sm (by omega)
      have free : t ∈ spent := by
        simp only [ten,List.mem_cons,List.mem_nil_iff,or_false] at atom
        simp only [spent,List.mem_cons,List.mem_nil_iff,or_false]
        omega
      obtain ⟨m,mc,d⟩ := (by decide +kernel : ∀ t ∈ spent, ∃ m ∈ ten, t ∣ m+1) t free
      have ml := (by decide : ∀ m ∈ ten, m < 25000) m mc
      have source := tenIn m mc
      have mn : m ∉ S := fun ms => (not_le_of_gt ml) (floor m ms)
      have mp := (pm m).mpr ⟨source.1,source.2.1,source.2.2.1,mn⟩
      have eq := unique t tp t2 ts p pp m mp tpShift d
      omega
    rw [v1,mul_one] at hv
    have pos : 1 ≤ j := by
      by_contra! bad
      have zero : j=0 := by omega
      simp [hv,zero] at ue
    have cap : j ≤ 7 := by
      by_contra! ge
      have power := Nat.pow_le_pow_right (n:=2) (by decide) ge
      omega
    exact ⟨pcut,residue,j,pos,cap,by rw [hu,hv,mul_comm]⟩
  have required' (r) (hr : r ∈ ten) : Supplier n r := by
    have known : ∀ t ∈ ten, t.Prime ∧ t ≠ 2 ∧ t < 25000 := by
      intro t ht
      simp only [ten,List.mem_cons,List.mem_nil_iff,or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
    obtain ⟨pr,ne,lt⟩ := known r hr
    have dv := required r hr
    have pos := pr.factorization_pos_of_dvd hn.2.ne' dv
    have no : ¬2 ≤ n.factorization r := fun he => (not_le_of_gt lt)
      (floor r ((mem r).mpr ⟨pr,ne,(pr.pow_dvd_iff_le_factorization hn.2.ne').mpr he⟩))
    refine ⟨pr,ne,dv,?_⟩
    rw [show n.factorization r = 1 by omega]; decide
  have small' (r) (hr : Simple n S r) (rl : r < 68378) : r ∈ ten := by
    obtain ⟨pr,ne,dv,ns⟩ := hr
    have rs := small r pr dv (fun sq => ns ((mem r).mpr ⟨pr,ne,sq⟩)) rl
    simpa [ten] using rs.resolve_left ne
  have flags (r) (lst : r ∈ [126943,131071]) (sr : Simple n S r) : False := by
    obtain ⟨pr,ne,dv,ns⟩ := sr
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at lst
    rcases lst with rfl | rfl
    · exact ns ((mem _).mpr ⟨pr,ne,f126 dv⟩)
    · exact ns ((mem _).mpr ⟨pr,ne,f131 dv⟩)
  refine ⟨fun b listed only r pr ne dv ns smallR =>
      four_cover hn mem required' floor listed only small' flags r ⟨pr,ne,dv,ns⟩ smallR,
    fun _ bs least bmax odd => odd_least_choices hn mem required' floor small' bs least bmax odd,?_⟩
  intro b bs large
  by_cases hit : ∃ p, Simple n S p ∧ p ≤ 2^22 ∧ b ∣ p+1
  · obtain ⟨p,ps,px,edge⟩ := hit
    obtain ⟨lo,res,shape⟩ := supplier_shape hn mem a48 floor required' small' bs ps px edge
    exact Or.inl ⟨p,ps.1,ps.2.2.1,fun sq => ps.2.2.2 ((mem p).mpr ⟨ps.1,ps.2.1,sq⟩),
      lo,px,res,shape⟩
  right
  intro r prime ne dv ns rx
  let shortPool : List ℕ := ten ++ [524287,1048573,1769281,2031103]
  have closed : (products (2^22+1) (generators 22 [] shortPool)).all
      (fun k => !(candidate 68378 [126943,131071] (k-1)) || shortPool.contains (k-1)) = true := by
    decide +kernel
  apply shift_cover hn mem required' floor (Simple n S) (fun _ h => h)
    (fun _ h => simple_supplies hn.2.ne' mem h) [] shortPool [126943,131071]
    (fun _ h => List.mem_append_left _ h) (by decide) ?_ ?_ closed r ⟨prime,ne,dv,ns⟩ rx
  · intro p hp upper t ts divs
    have bound := Nat.le_of_dvd (Nat.succ_pos p) divs
    by_cases eq : t=b
    · exact (hit ⟨p,hp,upper,eq ▸ divs⟩).elim
    · have ge := large t ts eq
      clear * - upper bound ge; omega
  · intro p hp _ nc
    have lo : 68378 ≤ p := by by_contra! lt; exact nc (List.mem_append_left _ (small' p hp lt))
    exact ⟨by omega,lo,fun listed => flags p listed hp⟩

private theorem local_consequences {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (mem : ∀ t, t ∈ S ↔ t.Prime ∧ t ≠ 2 ∧ t^2 ∣ n)
    (a48 : 48 ≤ padicValNat 2 n) (floor : ∀ t ∈ S, 25000 ≤ t) (card : S.card ≤ 298)
    (thin : ∏ z ∈ S, (1+5/(z:ℚ)) ≤ 5001/5000)
    (required : ∀ r ∈ [3,5,7,19,31,223,607,3967,8191,16381], r ∣ n)
    (small : ∀ r : ℕ, r.Prime → r ∣ n → ¬r^2 ∣ n → r < 68378 →
      r=2 ∨ r=3 ∨ r=5 ∨ r=7 ∨ r=19 ∨ r=31 ∨ r=223 ∨ r=607 ∨ r=3967 ∨ r=8191 ∨ r=16381)
    (f126 : 126943 ∣ n → 126943^2 ∣ n) (f131 : 131071 ∣ n → 131071^2 ∣ n) :
    (∀ b ∈ S, b ∈ [65537,114689,126943,131071] → ∃ r ∈ S, r ≠ b ∧ r ≤ 2^29) ∧
    (∀ b ∈ S, (∀ t ∈ S, b ≤ t) → b ≤ 180000 → Odd (n.factorization b) → b=126943 ∨ b=131071) ∧
    (∀ b ∈ S, (∀ r ∈ S, r ≠ b → 2^46 < r) → (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬p^2 ∣ n ∧ 68378 ≤ p ∧ p ≤ 2^22 ∧ p%3=1 ∧
      ∃ j, 1 ≤ j ∧ j ≤ 7 ∧ p+1 = 2^j*b)) := by
  obtain ⟨cover,odds,isolated⟩ := shift_pools hn mem a48 floor required small f126 f131
  refine ⟨?_,odds,?_⟩
  · intro b bs listed
    by_contra! large
    have only (r) (hr : r ∈ S) (rx : r ≤ 2^29) : r=b := by
      by_contra ne; exact (not_lt_of_ge rx) (large r hr ne)
    let pool : Finset ℕ := ([3,5,7,19,31,223,607,3967,8191,16381,262147,524287,1048573,1769281,2031103,4194271,7077127,14154247,16248703,16248823,16777183] : List ℕ).toFinset
    apply cover_impossible (C:=pool) hn mem a48 floor card thin bs large (by decide)
      (by decide : 2 ≤ (2:ℕ)^24) (by norm_num) (6/1000000) (by norm_num) ?_ ?_ ?_
    · rw [show pool.card = 21 by decide +kernel]; norm_num
    · decide +kernel
    · exact fun r pr ne dv ns cut => List.mem_toFinset.mpr (cover b listed only r pr ne dv ns cut)
  · intro b bs large
    rcases isolated b bs large with found | missing
    · exact found
    let pool : Finset ℕ := ([3,5,7,19,31,223,607,3967,8191,16381,524287,1048573,1769281,2031103] : List ℕ).toFinset
    apply False.elim
    apply cover_impossible (C:=pool) hn mem a48 floor card thin bs large (by decide)
      (by decide : 2 ≤ (2:ℕ)^22) (by norm_num) (1055/100000000) (by norm_num) ?_ ?_ ?_
    · rw [show pool.card = 14 by decide +kernel]; norm_num
    · decide +kernel
    · exact fun r pr ne dv ns cut => List.mem_toFinset.mpr (missing r pr ne dv ns cut)

/-- Each of the four listed bases forces a second repeated prime at most `2^29`.
The same bound holds outside any least repeated prime of odd exponent.
A base isolated up to `2^46` has a simple prime of the form `2^j*b-1`. -/
theorem thin_prime_cutoffs {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (mem : ∀ t, t ∈ S ↔ t.Prime ∧ t ≠ 2 ∧ t^2 ∣ n)
    (a48 : 48 ≤ padicValNat 2 n) (floor : ∀ t ∈ S, 25000 ≤ t) (card : S.card ≤ 298)
    (thin : ∏ z ∈ S, (1+5/(z:ℚ)) ≤ 5001/5000) (lower : 31653/31652 < ∏ z ∈ S, (1+5/(z:ℚ)))
    (required : ∀ r ∈ [3,5,7,19,31,223,607,3967,8191,16381], r ∣ n)
    (small : ∀ r : ℕ, r.Prime → r ∣ n → ¬r^2 ∣ n → r < 68378 →
      r=2 ∨ r=3 ∨ r=5 ∨ r=7 ∨ r=19 ∨ r=31 ∨ r=223 ∨ r=607 ∨ r=3967 ∨ r=8191 ∨ r=16381)
    (f126 : 126943 ∣ n → 126943^2 ∣ n) (f131 : 131071 ∣ n → 131071^2 ∣ n) :
    (∀ b ∈ S, b ∈ [65537,114689,126943,131071] → ∃ r ∈ S, r ≠ b ∧ r ≤ 2^29) ∧
    (∀ b ∈ S, (∀ t ∈ S, b ≤ t) → Odd (n.factorization b) → ∃ r ∈ S, r ≠ b ∧ r ≤ 2^29) ∧
    (∀ b ∈ S, (∀ r ∈ S, r ≠ b → 2^46 < r) → (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬p^2 ∣ n ∧ 68378 ≤ p ∧ p ≤ 2^22 ∧ p%3=1 ∧
      ∃ j, 1 ≤ j ∧ j ≤ 7 ∧ p+1 = 2^j*b)) := by
  obtain ⟨four,oddCases,shape⟩ := local_consequences hn mem a48 floor card thin required small f126 f131
  refine ⟨four,?_,shape⟩
  intro b bs least odd
  by_contra! large
  have cap := single_small_base_cap (M:=180000) bs card large lower (by decide) (by decide)
    (by norm_num) (by norm_num)
  have listed : b ∈ ([65537,114689,126943,131071] : List ℕ) := by
    rcases oddCases b bs least cap.le odd with h | h <;> rw [h] <;> decide
  obtain ⟨r,rs,ne,rb⟩ := four b bs listed
  exact (not_lt_of_ge rb) (large r rs ne)

/-- With the two least repeated primes fixed, bound the whole exponent of two. -/
def H1 : Prop :=
  ∀ b r : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-S.card)) ≤ 2101/2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z:ℚ)+1)/((z:ℚ)-2-N.card)) ≤ 2101/2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z%3=2) ∧ ∀ z ∈ N, z%3=2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1+5/(z:ℚ)) ≤ 5001/5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬7933 ∣ n → 16381 ∣ n → ¬19423 ∣ n →
    (126943 ∣ n → 126943^2 ∣ n) → (131071 ∣ n → 131071^2 ∣ n) →
    31653/31652 < ∏ z ∈ S, (1+5/(z:ℚ)) → S.card ≤ 298 →
    (∀ p : ℕ, p.Prime → p ∣ n → ¬p^2 ∣ n → p < 68378 →
      p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=19 ∨ p=31 ∨ p=223 ∨ p=607 ∨ p=3967 ∨ p=8191 ∨ p=16381) →
    2 ≤ S.card → b ∈ S → r ∈ S → b < 47162223 → b < r →
    (∀ z ∈ S, b ≤ z) → (∀ z ∈ S, z ≠ b → r ≤ z) → padicValNat 2 n ≤ A

/-- For an isolated even-exponent base, the dyadic order and the next repeated prime
cannot both escape every bound. -/
def H2 : Prop :=
  ∀ b : ℕ, ∃ J : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-S.card)) ≤ 2101/2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z:ℚ)+1)/((z:ℚ)-2-N.card)) ≤ 2101/2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z%3=2) ∧ ∀ z ∈ N, z%3=2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1+5/(z:ℚ)) ≤ 5001/5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬7933 ∣ n → 16381 ∣ n → ¬19423 ∣ n →
    (126943 ∣ n → 126943^2 ∣ n) → (131071 ∣ n → 131071^2 ∣ n) →
    31653/31652 < ∏ z ∈ S, (1+5/(z:ℚ)) → S.card ≤ 298 →
    (∀ p : ℕ, p.Prime → p ∣ n → ¬p^2 ∣ n → p < 68378 →
      p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=19 ∨ p=31 ∨ p=223 ∨ p=607 ∨ p=3967 ∨ p=8191 ∨ p=16381) →
    2 ≤ S.card → b ∈ S → b < 158260 → Even (n.factorization b) →
    b ∉ ([65537,114689,126943,131071] : List ℕ) → (∀ z ∈ S, z ≠ b → 2^46 < z) →
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬p^2 ∣ n ∧ 68378 ≤ p ∧ p ≤ 2^22 ∧ p%3=1 ∧
      ∃ j, 1 ≤ j ∧ j ≤ 7 ∧ p+1 = 2^j*b) →
    16 ≤ padicValNat 2 (padicValNat 2 n) →
    padicValNat 2 (padicValNat 2 n) ≤ J ∨ ∃ z ∈ S, z ≠ b ∧ z ≤ J

lemma finite_maximum (f : ℕ → ℕ) (L : ℕ) : ∃ B, ∀ i ≤ L, f i ≤ B := by
  induction L with
  | zero =>
    exact ⟨f 0,fun i hi => (Nat.le_zero.mp hi) ▸ le_rfl⟩
  | succ L ih =>
    obtain ⟨B,hB⟩ := ih
    refine ⟨max B (f (L+1)),fun i hi => ?_⟩
    rcases Nat.lt_or_eq_of_le hi with lt | rfl
    · exact (hB i (Nat.le_of_lt_succ lt)).trans (le_max_left _ _)
    · exact le_max_right _ _

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
  classical
  intro pair dyadic
  choose A hA using pair
  choose J hJ using dyadic
  obtain ⟨Jmax,hJmax⟩ := finite_maximum J 158260
  let K := max 15 Jmax
  let R := max (max (2^46) K) (Nat.fermatNumber K)
  choose M hM using fun b => finite_maximum (A b) R
  obtain ⟨U,hU⟩ := finite_maximum M 47162223
  intro q qrange
  refine ⟨U,?_⟩
  intro n hn ns S mem size ratio a4 d3 d5 d7 d19 evenN a16 a64 d31 d223 d607 d3967 a48
    thin floor d8191 nd7933 d16381 nd19423 f126 f131 lower card small two qs
  let b := S.min' ⟨q,qs⟩
  have bs : b ∈ S := S.min'_mem _
  have least (t) (ts : t ∈ S) : b ≤ t := S.min'_le _ ts
  have bhi : b < 47162223 := (least q qs).trans_lt (Finset.mem_Ico.mp qrange).2
  clear qrange
  have nonempty : (S.erase b).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem bs]; clear * - two; omega)
  let r := (S.erase b).min' nonempty
  have re : r ∈ S.erase b := (S.erase b).min'_mem _
  obtain ⟨rb,rs⟩ := Finset.mem_erase.mp re
  have nextLeast (t) (ts : t ∈ S) (ne : t ≠ b) : r ≤ t :=
    (S.erase b).min'_le _ (Finset.mem_erase.mpr ⟨ne,ts⟩)
  have rbound : r ≤ R := by
    by_cases low : r ≤ 2^46
    · exact low.trans ((le_max_left _ _).trans (le_max_left _ _))
    have large (t) (ts : t ∈ S) (ne : t ≠ b) : 2^46 < t :=
      (lt_of_not_ge low).trans_le (nextLeast t ts ne)
    have cap := single_small_base_cap (M:=158261) bs card large lower (by decide) (by decide)
      (by norm_num) (by norm_num)
    have bsmall : b < 158260 := by
      by_contra! h
      have eq : b=158260 := by clear * - cap h; omega
      have prime := ((mem b).mp bs).1
      rw [eq] at prime
      exact (by norm_num : ¬Nat.Prime 158260) prime
    have jcap : J b ≤ K := (hJmax b bsmall.le).trans (le_max_right _ _)
    by_cases near : r ≤ J b
    · exact (near.trans jcap).trans ((le_max_right _ _).trans (le_max_left _ _))
    have req (m) (hm : m ∈ [3,5,7,19,31,223,607,3967,8191,16381]) : m ∣ n := by
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hm
      rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
    obtain ⟨special,oddCases,companion⟩ := thin_prime_cutoffs hn mem a48 floor card thin lower req small f126 f131
    have out : b ∉ ([65537,114689,126943,131071] : List ℕ) := by
      intro listed
      obtain ⟨z,zs,ne,zb⟩ := special b bs listed
      have zlo := large z zs ne
      clear * - zlo zb; omega
    have beven : Even (n.factorization b) := by
      by_contra h
      obtain ⟨z,zs,ne,zb⟩ := oddCases b bs least (Nat.not_even_iff_odd.mp h)
      have zlo := large z zs ne
      clear * - zlo zb; omega
    let a := padicValNat 2 n
    have apos : 0 < a := (by decide : 0 < 48).trans_le a48
    obtain ⟨k,t,ot,rep⟩ := Nat.exists_eq_two_pow_mul_odd apos.ne'
    have kv : padicValNat 2 a = k := by
      rw [rep,padicValNat.mul (by positivity) ot.pos.ne',padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd ot.not_two_dvd_nat,add_zero]
    have h4 : 4 ≤ k := kv ▸ (padicValNat_dvd_iff_le (p:=2) (n:=4) apos.ne').mp a16
    have kbound : k ≤ K := by
      by_cases deep : 16 ≤ k
      · have bound := hJ b n hn ns S mem size ratio a4 d3 d5 d7 d19 evenN a16 a64 d31 d223 d607 d3967
          a48 thin floor d8191 nd7933 d16381 nd19423 f126 f131 lower card small two bs bsmall beven out
          large (companion b bs large) (kv.symm ▸ deep)
        rcases bound with order | ⟨z,zs,ne,sz⟩
        · exact (kv ▸ order).trans jcap
        · exact (near ((nextLeast z zs ne).trans sz)).elim
      · exact (show k ≤ 15 by clear * - deep; omega).trans (le_max_left _ _)
    obtain ⟨p,ps,pp,_,dvd,_⟩ :=
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.FermatKernel.exists_mem_fermat
        hn (dvd_of_one_le_padicValNat ((by decide : 1 ≤ 48).trans a48)) d5 mem floor h4 rep ot
    have ne : p ≠ b := by
      intro eq
      have bd : b ∣ Nat.fermatNumber k := eq ▸ dvd
      have bp := ((mem b).mp bs).1
      have hk := (small_fermat_factor ((by decide : 1 < 4).trans_le h4) bp bd bsmall).2
      rcases small_fermat_factor_class h4 (hk.trans (by decide)) bp (floor b bs) bsmall bd with h | h
      · apply out
        rw [h.2]; decide
      · apply out
        rw [h.2]; decide
    exact (nextLeast p ps ne).trans ((Nat.le_of_dvd ((by decide : 0 < 3).trans_le (Nat.three_le_fermatNumber k)) dvd).trans
      ((Nat.fermatNumber_mono kbound).trans (le_max_right _ _)))
  have localBound := hA b r n hn ns S mem size ratio a4 d3 d5 d7 d19 evenN a16 a64 d31 d223 d607
    d3967 a48 thin floor d8191 nd7933 d16381 nd19423 f126 f131 lower card small two bs rs
    bhi (lt_of_le_of_ne (least r rs) rb.symm) least nextLeast
  exact localBound.trans ((hM b r rbound).trans (hU b bhi.le))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R3
