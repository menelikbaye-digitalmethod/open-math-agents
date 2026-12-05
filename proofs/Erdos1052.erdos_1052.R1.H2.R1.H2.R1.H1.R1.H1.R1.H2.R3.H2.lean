import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R3

/-!
A uniform bound on all the repeated odd primes gives the required bound
on repeated prime powers below the moving cutoff.

If the reciprocal sum over the repeated primes were at most 1/(4·10¹²),
none could enter the finite successor tables used below. The exact balance
of the unitary-divisor product forces a contradiction in every one of 54
branches. Large simple factors are bounded by contracting their prime
chains and summing the possible dyadic sources. The given product budget
then converts the positive reciprocal sum into the fixed cardinality bound.

The general tail method was first developed in the related reduction
#40260. This proof verifies the finite windows for the 607/3967 family.
-/

private abbrev q8a : ℕ := 16248703
private abbrev q8b : ℕ := 33554167
private abbrev q8c : ℕ := 233803903
private abbrev q8d : ℕ := 16777183
private abbrev q8e : ℕ := 116916223
private abbrev q8f : ℕ := 2079833983
private abbrev q8g : ℕ := 2147483647
private abbrev q8h : ℕ := 1073733343
private abbrev q8i : ℕ := 5091590143
private abbrev q8j : List (ℕ × ℕ) := [(3,5),(5,19),(7,223),(19,607),(31,3967),(607,19423),(3967,126943),(19423,155383)]
private abbrev q8k : ℕ := 259979263
private abbrev q8l : List (ℕ × ℕ) := [(3,5),(5,19),(7,223),(19,607),(31,3967),(607,19423),(8191,262111),(19423,155383),(262111,524221)]
private abbrev q8m : List (ℕ × ℕ) := [(3,5),(5,19),(7,223),(19,607),(31,3967),(607,19423),(3967,126943),(8191,262111),(262111,524221)]
private abbrev q8n : List ℕ := [1769281,1048573,524287,524221,262111,155383,131071,19423,8191,3,5,7,19,31,223,607,3967]
private abbrev q8o : ℕ := 100000000
private abbrev q8p : List ℕ := [5,7,11,13,17,23,29,31,41,47,71,89,197,1447]
private abbrev q8q : ℕ := 67108351
private abbrev q8r : List ℕ := [1048573,524287,524221,262111,155383,131071,19423,8191,3,5,7,19,31,223,607,3967]
private abbrev q8s : List ℕ := [1048573,524287,524221,262111,131071,126943,19423,8191,3,5,7,19,31,223,607,3967]
private abbrev q8t : List ℕ := [4194271,524287,155383,131071,126943,19423,8191,3,5,7,19,31,223,607,3967]
private abbrev q8u : List ℕ := [524287,524221,262111,155383,131071,19423,8191,3,5,7,19,31,223,607,3967]
private abbrev q8v : List ℕ := [524287,524221,262111,131071,126943,19423,8191,3,5,7,19,31,223,607,3967]
private abbrev q8w : List (ℕ × ℕ) := [(3,5),(5,19),(7,223),(19,607),(31,3967),(607,19423),(3967,126943)]
private abbrev q8x : List ℕ := [524287,155383,131071,126943,19423,8191,3,5,7,19,31,223,607,3967]
private abbrev q8y : List ℕ := [524221,262111,155383,131071,19423,8191,3,5,7,19,31,223,607,3967]
private abbrev q8z : List ℕ := [524221,262111,131071,126943,19423,8191,3,5,7,19,31,223,607,3967]
private abbrev q8aa : List ℕ := [262111,155383,131071,19423,8191,3,5,7,19,31,223,607,3967]
private abbrev q8ab : List ℕ := [262111,155383,126943,19423,8191,3,5,7,19,31,223,607,3967]
private abbrev q8ac : List ℕ := [262111,131071,126943,19423,8191,3,5,7,19,31,223,607,3967]
private abbrev q8ad : List ℕ := [155383,131071,126943,19423,8191,3,5,7,19,31,223,607,3967]
private abbrev q8ae : List (ℕ × ℕ) := [(3,5),(5,19),(7,223),(19,607),(31,3967),(607,19423)]
private abbrev q8af : List ℕ := [155383,131071,19423,8191,3,5,7,19,31,223,607,3967]
private abbrev q8ag : List ℕ := [155383,126943,19423,8191,3,5,7,19,31,223,607,3967]
private abbrev q8ah : List ℕ := [131071,126943,19423,8191,3,5,7,19,31,223,607,3967]
private abbrev q8ai : List ℕ := [3,5,7,19,31,223,607,3967]
private abbrev q8aj : List ℕ := [131071,19423,8191,3,5,7,19,31,223,607,3967]
private abbrev q8ak : List ℕ := [126943,19423,8191,3,5,7,19,31,223,607,3967]
private abbrev q8al : List ℕ := [126943,16381,8191,3,5,7,19,31,223,607,3967]
private abbrev q8am : List ℕ := [63463,19423,7933,3,5,7,19,31,223,607,3967]
private abbrev q8an : List ℕ := [4194271,1048573,1048447,262111,16381,7933]
private abbrev q8ao : List (ℕ × ℕ) := [(3,5),(5,19),(7,223),(19,607),(31,3967)]

namespace Erdos1052Cutoff
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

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

def oddPart (q : ℕ) := (q+1) / 2^(q+1).factorization 2

private theorem exp_eq {q u : ℕ} (h : oddPart q = u) :
    2^(q+1).factorization 2 * u = q+1 := by
  rw [← h]
  exact Nat.ordProj_mul_ordCompl_eq_self _ _

theorem dyadic_fiber (L : Finset ℕ) {u X : ℕ} (u0 : 0 < u) (X0 : 0 < X)
    (shape : ∀ q ∈ L, oddPart q = u ∧ X < q ∧ 2 ∣ q+1) :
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

end Erdos1052Cutoff

/- A uniform bound on the contribution of large primes with prescribed odd parts. -/

namespace Erdos1052Cutoff
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

def Supported (S : Finset ℕ) (u : ℕ) : Prop :=
  u ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S

theorem smooth_tail (L S D : Finset ℕ) {X : ℕ} (hX : 2 ≤ X)
    (hs : ∀ r ∈ S, r.Prime) (hD : ∀ u ∈ D, Supported S u)
    (hL : ∀ q ∈ L, X < q ∧ 2 ∣ q+1 ∧
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ q+1 → r ∈ S) :
    ∑ q ∈ L, 2 / ((q : ℚ)-1) ≤
      4 * ((D.card : ℚ)*(2 / X) +
        (∏ r ∈ S, (r : ℚ)/((r : ℚ)-1) - ∑ u ∈ D, 1/(u : ℚ))) := by
  classical
  let U := L.image oddPart ∪ D
  have dsub : D ⊆ U := Finset.subset_union_right
  have maps (q) (hq : q ∈ L) : oddPart q ∈ U :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ hq)
  have supp (u) (hu : u ∈ U) : Supported S u := by
    rcases Finset.mem_union.mp hu with hu | hu
    · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hu
      have neq : q+1 ≠ 0 := by omega
      refine ⟨(Nat.ordCompl_pos 2 neq).ne', fun r hr hd ↦ ?_⟩
      exact (hL q hq).2.2 r hr (fun eq ↦ by subst r; exact Nat.not_dvd_ordCompl Nat.prime_two neq hd)
        (hd.trans (Nat.ordCompl_dvd _ _))
    · exact hD u hu
  let F := fun u : ℕ ↦ ∑ q ∈ L.filter (fun q ↦ oddPart q = u), 1/((q : ℚ)+1)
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

end Erdos1052Cutoff

/- Bound the large simple-prime factors in the unitary divisor product. -/

namespace Erdos1052Cutoff
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

def tailMass (S D : Finset ℕ) (N X : ℕ) : ℚ :=
  (N : ℚ)*(2/X) + 4*((D.card : ℚ)*(2/X) +
    (∏ r ∈ S, (r : ℚ)/((r : ℚ)-1) - ∑ u ∈ D, 1/(u : ℚ)))

theorem high_product {P S D C : Finset ℕ} {a K K' X : ℕ}
    (hX : 2 ≤ X) (hS : ∀ r ∈ S, r.Prime) (hD : ∀ u ∈ D, Supported S u)
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ S)
    (balance : (2^a+1)*K'*∏ q ∈ P,(q+1) = 2^(a+1)*K*∏ q ∈ P,q)
    (low : ∀ q ∈ P, q ≤ X → q ∈ C)
    (mass : tailMass S D C.card X < 1) :
    ∏ q ∈ P.filter (fun q ↦ X < q), (1+1/(q : ℚ)) ≤
      1/(1-tailMass S D C.card X) := by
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
  have sumBound : ∑ q ∈ R, w q ≤ tailMass S D C.card X := by
    have he := Finset.sum_filter_add_sum_filter_not R (fun q ↦ g q ≠ 1) w
    change ∑ q ∈ T, w q + ∑ q ∈ L, w q = _ at he
    unfold tailMass
    change ∑ q ∈ L, w q ≤ _ at wl
    linarith
  have pos {q} (hq : q ∈ R) : (1 : ℚ) < q := by exact_mod_cast (show 1 < q by have := large hq; omega)
  have wn (q) (hq : q ∈ R) : 0 ≤ w q := div_nonneg (by norm_num) (by linarith [pos hq])
  have eq : ∏ q ∈ R, β q = ∏ q ∈ R, (1+w q) := by
    apply Finset.prod_congr rfl
    intro q hq
    dsimp [β,w]
    field_simp [ne_of_gt (sub_pos.mpr (pos hq))]
    <;> ring
  have prod0 : 0 ≤ ∏ q ∈ R, (1+w q) :=
    Finset.prod_nonneg fun q hq ↦ by linarith [wn q hq]
  refine path.trans ?_
  rw [eq,le_div_iff₀ (by linarith : 0 < 1-tailMass S D C.card X)]
  have hs := one_sub_sum_mul_prod_le R w wn
  nlinarith [mul_nonneg (sub_nonneg.mpr sumBound) prod0]

end Erdos1052Cutoff

/- The residual two-adic budget bounds the number and product of the large simple primes. -/

namespace Erdos1052Cutoff
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

def simple (n : ℕ) (S : Finset ℕ) := (n.primeFactors.erase 2).filter (fun r ↦ r ∉ S)
def low (n : ℕ) (S : Finset ℕ) (X : ℕ) := (simple n S).filter (fun r ↦ r ≤ X)
def high (n : ℕ) (S : Finset ℕ) (X : ℕ) := (simple n S).filter (fun r ↦ X < r)
def budget (n : ℕ) (S : Finset ℕ) (X : ℕ) :=
  padicValNat 2 n + 1 - S.card - ∑ q ∈ low n S X, (q+1).factorization 2

theorem mem_simple {n q : ℕ} {S : Finset ℕ} (hn : n ≠ 0) :
    q ∈ simple n S ↔ q.Prime ∧ q ≠ 2 ∧ q ∣ n ∧ q ∉ S := by
  simp only [simple, Finset.mem_filter, Finset.mem_erase, Nat.mem_primeFactors]
  tauto

theorem two_budget {n X : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n) :
    S.card + ∑ q ∈ low n S X, (q+1).factorization 2 + (high n S X).card ≤ padicValNat 2 n+1 := by
  classical
  let w := fun q : ℕ ↦ (1+q^n.factorization q).factorization 2
  let O := n.primeFactors.erase 2
  have oddweight {q : ℕ} (hq : q ∈ O) : 1 ≤ w q := by
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hq
    have odd := (Nat.prime_of_mem_primeFactors mem).odd_of_ne_two ne
    apply Nat.prime_two.factorization_pos_of_dvd (by omega)
    rw [add_comm, ← even_iff_two_dvd]
    exact (odd.pow).add_one
  have one {q} (hq : q ∈ simple n S) : w q = (q+1).factorization 2 := by
    obtain ⟨pr,ne,dv,ns⟩ := (mem_simple h.2.ne').mp hq
    have pos := pr.factorization_pos_of_dvd h.2.ne' dv
    have lt : ¬ 2 ≤ n.factorization q := fun he ↦
      ns ((hs q).mpr ⟨pr,ne,(pr.pow_dvd_iff_le_factorization h.2.ne').mpr he⟩)
    dsimp [w]
    rw [show n.factorization q = 1 by omega, pow_one, add_comm]
  have sumAll : ∑ q ∈ O, w q ≤ padicValNat 2 n+1 := by
    have he := congrArg (fun t : ℕ ↦ t.factorization 2) (prod_eq_two_mul h)
    change (∏ q ∈ n.primeFactors, (1+q^n.factorization q)).factorization 2 = (2*n).factorization 2 at he
    rw [Nat.factorization_prod (fun _ _ ↦ by positivity), Nat.factorization_mul (by decide) h.2.ne'] at he
    simp only [Finsupp.finsetSum_apply, Finsupp.add_apply, Nat.Prime.factorization_self Nat.prime_two,
      Nat.factorization_def n Nat.prime_two] at he
    refine (Finset.sum_le_sum_of_subset (Finset.erase_subset 2 n.primeFactors)).trans ?_
    change (∑ q ∈ n.primeFactors, (1+q^n.factorization q).factorization 2) ≤ _
    omega
  have rep : O.filter (fun q ↦ q ∈ S) = S := by
    ext q
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    intro hq
    obtain ⟨pr,ne,dv⟩ := (hs q).mp hq
    exact Finset.mem_erase.mpr ⟨ne,Nat.mem_primeFactors.mpr
      ⟨pr,(dvd_pow_self q (by decide : 2 ≠ 0)).trans dv,h.2.ne'⟩⟩
  have sw : S.card ≤ ∑ q ∈ S, w q := by
    calc
      _ = ∑ _q ∈ S, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun q hq ↦ oddweight ((by
        rw [← rep] at hq
        exact (Finset.mem_filter.mp hq).1) : q ∈ O)
  have lh : ∑ q ∈ low n S X, (q+1).factorization 2 = ∑ q ∈ low n S X, w q :=
    Finset.sum_congr rfl fun q hq ↦ (one (Finset.mem_filter.mp hq).1).symm
  have hw : (high n S X).card ≤ ∑ q ∈ high n S X, w q := by
    calc
      _ = ∑ _q ∈ high n S X, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun q hq ↦ oddweight (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have split := Finset.sum_filter_add_sum_filter_not O (fun q ↦ q ∈ S) w
  rw [rep] at split
  change ∑ q ∈ S, w q + ∑ q ∈ simple n S, w q = _ at split
  have parts := Finset.sum_filter_add_sum_filter_not (simple n S) (fun q ↦ q ≤ X) w
  simp only [not_le] at parts
  change ∑ q ∈ low n S X, w q + ∑ q ∈ high n S X, w q = _ at parts
  omega

theorem cardinal_tail {n X : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n) (hX : 0 < X)
    (room : budget n S X < X) :
    ∏ q ∈ high n S X, (1+1/(q : ℚ)) ≤ 1/(1-(budget n S X : ℚ)/X) := by
  have Xq : (0 : ℚ) < X := by exact_mod_cast hX
  have cap : (high n S X).card ≤ budget n S X := by
    have := two_budget (X := X) h hs
    unfold budget
    omega
  have bound : (∑ q ∈ high n S X, 1/(q : ℚ)) ≤ (budget n S X : ℚ)/X := by
    calc
      _ ≤ (high n S X).card • (1/(X : ℚ)) := Finset.sum_le_card_nsmul _ _ _
        (fun q hq ↦ one_div_le_one_div_of_le Xq (by exact_mod_cast (Finset.mem_filter.mp hq).2.le))
      _ ≤ _ := by
        rw [nsmul_eq_mul, mul_one_div]
        exact div_le_div_of_nonneg_right (by exact_mod_cast cap) Xq.le
  have pos : 0 < 1-(budget n S X : ℚ)/X := by
    have : (budget n S X : ℚ)/X < 1 := (div_lt_one Xq).mpr (by exact_mod_cast room)
    linarith
  rw [le_div_iff₀ pos]
  have e := one_sub_sum_mul_prod_le (high n S X) (fun q : ℕ ↦ 1/(q : ℚ)) (fun _ _ ↦ by positivity)
  have nonneg : 0 ≤ ∏ q ∈ high n S X, (1+1/(q : ℚ)) := Finset.prod_nonneg fun _ _ ↦ by positivity
  nlinarith [mul_nonneg (sub_nonneg.mpr bound) nonneg]

end Erdos1052Cutoff

/- Necessary inequalities for each finite set of small simple factors. -/

namespace Erdos1052Cutoff
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

def abundance (T : Finset ℕ) : ℚ := ∏ q ∈ T, (1+1/(q : ℚ))
def boost (n : ℕ) (S : Finset ℕ) : ℚ :=
  (1+1/(2 : ℚ)^(padicValNat 2 n)) * ∏ r ∈ S, (1+1/(r : ℚ)^2)

/-- The actual low simple factors must attain the stated lower abundance thresholds. -/
def Window (n : ℕ) (S : Finset ℕ) : Prop :=
  ∀ X : ℕ, 2 ≤ X →
    abundance (low n S X) ≤ 2 ∧
    (S.card + (∑ q ∈ low n S X, (q+1).factorization 2) + (high n S X).card ≤ padicValNat 2 n+1) ∧
    (∀ C D : Finset ℕ, low n S X ⊆ C → (∀ u ∈ D, Supported S u) →
      tailMass S D C.card X < 1 →
      2*(1-tailMass S D C.card X) ≤ boost n S * abundance (low n S X)) ∧
    (budget n S X < X →
      2*(1-(budget n S X : ℚ)/X) ≤ boost n S * abundance (low n S X))

theorem window_of_perfect {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n) (h2 : 2 ∣ n) : Window n S := by
  classical
  obtain ⟨K,K',P,hP,hK,KK,ratio,E,mem⟩ := setup7 h hs h2
  have link : P = simple n S := Finset.ext fun q ↦ (mem q).trans (mem_simple h.2.ne').symm
  subst P
  have K0 : K ≠ 0 := fun e ↦ ((hs 2).mp (hK 2 Nat.prime_two (e ▸ dvd_zero 2))).2.1 rfl
  have Kq : (0 : ℚ) < K := by exact_mod_cast Nat.pos_of_ne_zero K0
  let a := padicValNat 2 n
  let P := simple n S
  have hpos (q) (hq : q ∈ P) : 0 < q := (hP q hq).1.pos
  have hEq : (1+1/(2 : ℚ)^a) * ((K' : ℚ) / K) * abundance P = 2 := by
    have hY : (0 : ℚ) < ∏ q ∈ P, (q : ℚ) :=
      Finset.prod_pos fun q hq ↦ by exact_mod_cast hpos q hq
    have hcast : ((2 : ℚ)^a+1)*K'*∏ q ∈ P, ((q : ℚ)+1) =
        2^(a+1)*K*∏ q ∈ P,(q : ℚ) := by
      have e := congrArg (Nat.cast : ℕ → ℚ) E
      push_cast at e
      exact e
    have e : abundance P = (∏ q ∈ P, ((q : ℚ)+1)) / ∏ q ∈ P, (q : ℚ) := by
      rw [abundance,← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun q hq ↦ ?_
      have : (0 : ℚ) < q := by exact_mod_cast hpos q hq
      field_simp
    have powpos : (0 : ℚ) < (2 : ℚ)^a := by positivity
    rw [e]
    field_simp
    rw [pow_succ] at hcast
    linarith
  intro X X2
  have split : abundance (low n S X) * abundance (high n S X) = abundance P := by
    simpa only [abundance,low,high,not_le] using
      Finset.prod_filter_mul_prod_filter_not P (fun q ↦ q ≤ X) (fun q : ℕ ↦ 1+1/(q : ℚ))
  have base1 : (1 : ℚ) ≤ 1+1/(2 : ℚ)^a := by
    have : (0 : ℚ) ≤ 1/(2 : ℚ)^a := by positivity
    linarith
  have ratio1 : (1 : ℚ) ≤ (K' : ℚ)/K := (one_le_div Kq).mpr (by exact_mod_cast KK)
  have fac1 : (1 : ℚ) ≤ (1+1/(2 : ℚ)^a)*((K' : ℚ)/K) := one_le_mul_of_one_le_of_one_le base1 ratio1
  have abund1 (T : Finset ℕ) : 1 ≤ abundance T := one_le_prod_one_add T _ (fun _ _ ↦ by positivity)
  have bnd : (1+1/(2 : ℚ)^a)*((K' : ℚ)/K) ≤ boost n S := mul_le_mul_of_nonneg_left ratio (by positivity)
  have value : (1+1/(2 : ℚ)^a)*((K' : ℚ)/K)*abundance (low n S X)*abundance (high n S X) = 2 := by
    rw [mul_assoc,split,hEq]
  have lim (d : ℚ) (hd : d < 1) (hh : abundance (high n S X) ≤ 1/(1-d)) :
      2*(1-d) ≤ boost n S * abundance (low n S X) := by
    have l := mul_le_mul_of_nonneg_right bnd (by linarith [abund1 (low n S X)] : 0 ≤ abundance (low n S X))
    have v := mul_le_mul l hh (by linarith [abund1 (high n S X)]) (by nlinarith [abund1 (low n S X)])
    rw [value, mul_one_div] at v
    exact (le_div_iff₀ (by linarith)).mp v
  refine ⟨?_,two_budget h hs,?_,?_⟩
  · calc
      abundance (low n S X) ≤ abundance (low n S X) * ((1+1/(2 : ℚ)^a)*((K' : ℚ)/K)) :=
        le_mul_of_one_le_right (by linarith [abund1 (low n S X)]) fac1
      _ = (1+1/(2 : ℚ)^a)*((K' : ℚ)/K)*abundance (low n S X) := mul_comm _ _
      _ ≤ _ := (le_mul_of_one_le_right (by exact mul_nonneg (by linarith : 0 ≤ (1+1/(2 : ℚ)^a)*((K' : ℚ)/K)) (by linarith [abund1 (low n S X)])) (abund1 (high n S X))).trans_eq value
  · intro C D cover smooth hm
    exact lim _ hm (high_product X2 (fun r hr ↦ ((hs r).mp hr).1) smooth hP hK E
      (fun q hq small ↦ cover (Finset.mem_filter.mpr ⟨hq,small⟩)) hm)
  · intro room
    have Xpos : (0 : ℚ) < X := by exact_mod_cast (show 0 < X by omega)
    exact lim _ ((div_lt_one Xpos).mpr (by exact_mod_cast room)) (cardinal_tail h hs (by omega) room)

end Erdos1052Cutoff

/- Completeness of a computable candidate set for the simple prime factors below a cutoff. -/

namespace Erdos1052Cutoff
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

/-- All bounded products of the indicated prime powers. The first coordinate
is the prime and the second coordinate is its largest allowed exponent. -/
def products (V : ℕ) : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | (r,e) :: rest =>
    let smaller := products V rest
    (List.range (e+1)).flatMap fun k ↦
      (smaller.map (fun u ↦ r^k*u)).filter (fun t ↦ t ≤ V)

/-- Every positive bounded integer supported by the listed primes appears.
Repeating a base in the list only enlarges the set of generated products. -/
theorem products_complete (V : ℕ) (G : List (ℕ × ℕ)) {t : ℕ} (ht : 0 < t) (small : t ≤ V)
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

end Erdos1052Cutoff

/- An induction certificate for all simple prime divisors up to a fixed cutoff. -/

namespace Erdos1052Cutoff
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

def generators (s spent c : List ℕ) (h : ℕ) : List (ℕ × ℕ) :=
  ((2 :: s).map (fun r ↦ (r,h))) ++ ((c.filter (fun r ↦ r ∉ spent)).map (fun r ↦ (r,1)))

end Erdos1052Cutoff

/- An induction certificate for all simple prime divisors up to a fixed cutoff. -/

namespace Erdos1052Cutoff
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

theorem bounded_closed_cover {P : Finset ℕ} {s gen spent c : List ℕ} {a K K' X h : ℕ}
    (bounded : ∀ r ∈ s, r ≤ X+1 → r ∈ gen)
    (height : X+1 < 2^(h+1))
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (hK : ∀ r : ℕ, r.Prime → r ∣ K → r ∈ s.toFinset)
    (E : (2^a+1)*K'*∏ q ∈ P,(q+1) = 2^(a+1)*K*∏ q ∈ P,q)
    (spentParent : ∀ r ∈ spent, ∃ m ∈ P, m ∈ c ∧ r ∣ m+1)
    (eligible : ℕ → Prop) (necessary : ∀ q ∈ P, q ≤ X → q ∉ c → eligible q)
    (closed : ∀ t ∈ products (X+1) (generators gen spent c h),
      (t-1).Prime → eligible (t-1) → t-1 ∈ c) :
    ∀ q ∈ P, q ≤ X → q ∈ c := by
  obtain ⟨cl,_,uni,_,_,sq,_⟩ := facts hP hK E
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro hq small
    by_contra nc
    have pos : 0 < q+1 := by omega
    have member : q+1 ∈ products (X+1) (generators gen spent c h) := by
      apply products_complete _ _ pos (by omega)
      intro r pr dv
      by_cases big : r = 2 ∨ r ∈ s
      · refine ⟨h,List.mem_append_left _ (List.mem_map.mpr ⟨r,List.mem_cons.mpr (big.imp_right fun m ↦ bounded r m ((Nat.le_of_dvd pos dv).trans (by omega))),rfl⟩),?_⟩
        by_contra! tooLarge
        have power : 2^(h+1) ≤ r^(q+1).factorization r := by
          calc
            2^(h+1) ≤ r^(h+1) := Nat.pow_le_pow_left pr.two_le _
            _ ≤ _ := Nat.pow_le_pow_right pr.pos tooLarge
        have le := Nat.le_of_dvd pos (Nat.ordProj_dvd (q+1) r)
        omega
      · push Not at big
        have ns : r ∉ s.toFinset := by simpa using big.2
        have rp := cl r pr big.1 ns q hq dv
        have twice := two_mul_le pr big.1 (hP q hq).1 (hP q hq).2 dv
        have rc := ih r (by have := pr.two_le; omega) rp (by have := pr.two_le; omega)
        have free : r ∉ spent := by
          intro used
          obtain ⟨m,hm,hmc,edge⟩ := spentParent r used
          exact nc (uni r pr big.1 ns q hq m hm dv edge ▸ hmc)
        refine ⟨1,List.mem_append_right _ (List.mem_map.mpr
          ⟨r,List.mem_filter.mpr ⟨rc,by simpa using free⟩,rfl⟩),?_⟩
        by_contra! large
        exact sq r pr big.1 ns q hq (by simpa only [pow_two] using
          (pr.pow_dvd_iff_le_factorization pos.ne').mpr (show 2 ≤ (q+1).factorization r from large))
    have answer := closed (q+1) member (by simpa using (hP q hq).1) (by simpa using necessary q hq small nc)
    exact nc (by simpa using answer)

end Erdos1052Cutoff

namespace Erdos1052ThinSingle
open Erdos1052Cutoff

def denied (ds : List ℕ) (q : ℕ) : Bool := ds.any fun d ↦ 1 < d && d < q && q % d == 0

theorem not_denied {q : ℕ} (pq : q.Prime) (ds : List ℕ) : denied ds q = false := by
  cases eq : denied ds q with
  | false => rfl
  | true =>
    obtain ⟨d,_,test⟩ := List.any_eq_true.mp eq
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at test
    obtain ⟨⟨lo,hi⟩,dvd⟩ := test
    rcases (Nat.dvd_prime pq).mp (Nat.dvd_of_mod_eq_zero dvd) with eq | eq <;> omega


theorem abundance_mono {A B : Finset ℕ} (s : A ⊆ B) : abundance A ≤ abundance B :=
  Finset.prod_le_prod_of_subset_of_one_le s (fun _ _ ↦ by positivity)
    (fun _ _ _ ↦ le_add_of_nonneg_right (by positivity))


def weight (S : Finset ℕ) : ℚ := ∑ r ∈ S, 1/((r:ℚ)-1)


end Erdos1052ThinSingle

/- Sparse repeated-prime supports yield a uniform window on the 8191 branch. -/

namespace Erdos1052Eight
open Erdos1052Cutoff
open Erdos1052ThinSingle (denied not_denied weight)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

def anchors : List ℕ := q8ai
def threshold : ℕ := 4000000000000
def gain : ℚ := (1+1/(2:ℚ)^48)*(threshold/(threshold-1:ℚ))
def mass (N X : ℕ) : ℚ := (2*(N:ℚ)+8)/X + 4/((threshold:ℚ)-1)

structure Family (n : ℕ) (S : Finset ℕ) : Prop where
  perfect : Erdos1052.IsUnitaryPerfect n
  repeats : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n
  large : 48 ≤ padicValNat 2 n
  floor : ∀ r ∈ S, 25000 ≤ r
  always : ∀ r ∈ anchors, r ∈ simple n S
  small : ∀ r ∈ simple n S, r < 5057 → r ∈ anchors
  residue : ∀ r ∈ simple n S, 5057 ≤ r → r%3=1

structure Sparse (P : Finset ℕ) : Prop where
  primes : ∀ q ∈ P, q.Prime ∧ q ≠ 2
  always : ∀ q ∈ anchors, q ∈ P
  small : ∀ q ∈ P, q < 5057 → q ∈ anchors
  residue : ∀ q ∈ P, 5057 ≤ q → q%3=1
  lower : ∀ A : Finset ℕ, A ⊆ P → abundance A ≤ 2
  window : ∀ X : ℕ, 2 ≤ X → X+1 ≤ threshold →
    ∀ C : Finset ℕ, (∀ q ∈ P, q ≤ X → q ∈ C) → mass C.card X < 1 →
    2*(1-mass C.card X) ≤ gain * abundance C
  close : ∀ {X h : ℕ} {spent C : List ℕ} (E : ℕ → Prop), X+1 ≤ threshold → X+1 < 2^(h+1) →
    (∀ r ∈ spent, ∃ m ∈ P, m ∈ C ∧ r ∣ m+1) →
    (∀ q ∈ P, q ≤ X → q ∉ C → E q) →
    (∀ t ∈ products (X+1) (generators [] spent C h), (t-1).Prime → E (t-1) → t-1 ∈ C) →
    ∀ q ∈ P, q ≤ X → q ∈ C

theorem sparse_of_tiny {n : ℕ} {S : Finset ℕ} (h : Family n S) (tiny : weight S ≤ 1/(threshold:ℚ)) :
    Sparse (simple n S) := by
  have rpos (r) (hr : r ∈ S) : (2:ℚ) ≤ r := by exact_mod_cast (show 2 ≤ r by have := h.floor r hr; omega)
  have nn (r) (hr : r ∈ S) : 0 ≤ 1/((r:ℚ)-1) := div_nonneg (by norm_num) (by linarith [rpos r hr])
  have distant (r) (hr : r ∈ S) : threshold < r := by
    have h1 := (Finset.single_le_sum nn hr).trans tiny
    have p : (0:ℚ) < (r:ℚ)-1 := by linarith [rpos r hr]
    have le := (div_le_div_iff₀ p (by decide +kernel : (0:ℚ)<threshold)).mp h1
    exact_mod_cast (show (threshold:ℚ) < r by linarith)
  let M := ∏ r ∈ S, (1+1/((r:ℚ)-1))
  have M0 : 0 ≤ M := Finset.prod_nonneg fun r hr ↦ by linarith [nn r hr]
  have geom := one_sub_sum_mul_prod_le S (fun r ↦ 1/((r:ℚ)-1)) nn
  change (1-weight S)*M ≤ 1 at geom
  have Mle : M ≤ (threshold:ℚ)/(threshold-1) := by
    have x := mul_nonneg (sub_nonneg.mpr tiny) M0
    norm_num [threshold] at x ⊢
    linarith
  have formula : ∏ r ∈ S, ((r:ℚ)/(r-1)) = M := by
    apply Finset.prod_congr rfl
    intro r hr
    have p := rpos r hr
    field_simp [show (r:ℚ)-1 ≠ 0 by linarith]
    <;> ring
  have E : ∏ r ∈ S, (1+1/(r:ℚ)^2) ≤ M := by
    apply Finset.prod_le_prod (fun r _ ↦ by positivity)
    intro r hr
    have p := rpos r hr
    have hp : 0 < (r:ℚ)-1 := by linarith
    have big : (r:ℚ)-1 ≤ (r:ℚ)^2 := by nlinarith [sq_nonneg ((r:ℚ)-1)]
    linarith [one_div_le_one_div_of_le hp big]
  have two : 2 ∣ n := dvd_of_one_le_padicValNat (by have := h.large; omega)
  obtain ⟨K,K',P,hP,hK,_,_,bal,pm⟩ := setup7 h.perfect h.repeats two
  have eq : P = simple n S := Finset.ext fun q ↦ (pm q).trans (mem_simple h.perfect.2.ne').symm
  subst P
  have lower (A : Finset ℕ) (sub : A ⊆ simple n S) : abundance A ≤ 2 := by
    let X := max 2 (A.sup id)
    have sublow : A ⊆ low n S X := by
      intro q hq
      exact Finset.mem_filter.mpr ⟨sub hq,(Finset.le_sup (f := id) hq).trans (le_max_right _ _)⟩
    exact (Erdos1052ThinSingle.abundance_mono sublow).trans (window_of_perfect h.perfect h.repeats two X (le_max_left _ _)).1
  refine ⟨hP,h.always,h.small,h.residue,lower,?_,?_⟩
  · intro X X2 _ C cover room
    have lowC : low n S X ⊆ C := fun q hq ↦ cover q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2
    have cap : tailMass S {1} C.card X ≤ mass C.card X := by
      simp only [tailMass,Finset.card_singleton,Finset.sum_singleton,Nat.cast_one,div_one,formula,mass]
      have rewriteMass : (C.card:ℚ)*(2/X)+4*(2/X+(M-1)) = (2*(C.card:ℚ)+8)/X + 4*(M-1) := by ring
      rw [one_mul,rewriteMass]
      apply add_le_add_right
      norm_num [threshold] at Mle ⊢
      linarith only [Mle]
    have dOk : ∀ r ∈ ({1} : Finset ℕ), Supported S r := by
      intro r hr
      obtain rfl := Finset.mem_singleton.mp hr
      exact ⟨by decide,fun q pq dv ↦ absurd (Nat.dvd_one.mp dv) pq.ne_one⟩
    have win := (window_of_perfect h.perfect h.repeats two X X2).2.2.1 C _ lowC dOk (cap.trans_lt room)
    have smaller : (2:ℚ)^48 ≤ (2:ℚ)^padicValNat 2 n := pow_le_pow_right₀ (by norm_num) h.large
    have c : (1+1/(2:ℚ)^padicValNat 2 n) ≤ 1+1/(2:ℚ)^48 := by
      linarith [one_div_le_one_div_of_le (by positivity) smaller]
    have gp : boost n S ≤ gain :=
      mul_le_mul c (E.trans Mle) (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity)
    have upper := mul_le_mul gp (Erdos1052ThinSingle.abundance_mono lowC)
      (Finset.prod_nonneg (fun _ _ ↦ by positivity)) (show 0 ≤ gain by unfold gain; norm_num [threshold])
    linarith
  · intro X ht spent C eligible size height parents necessary check
    apply bounded_closed_cover (s := S.toList) _ height hP (by simpa using hK) bal parents eligible necessary check
    intro r hr le
    have := distant r (Finset.mem_toList.mp hr)
    omega

end Erdos1052Eight

/- An individually checkable cutoff and factor table for each branch. -/
namespace Erdos1052Eight
open Erdos1052Cutoff
open Erdos1052ThinSingle (denied not_denied)

structure Trial where
  X : ℕ
  height : ℕ
  fixed : List ℕ
  ban : List ℕ
  pool : List ℕ
  edges : List (ℕ × ℕ)
  ds : List ℕ

def eligible (t : Trial) (q : ℕ) : Bool :=
  5057 ≤ q && q%2 == 1 && q%3 == 1 && !t.ban.contains q && !denied t.ds q

def accepts (t : Trial) : Bool :=
  2 ≤ t.X && t.X+1 ≤ threshold && t.X+1 < 2^(t.height+1) &&
  anchors.all t.pool.contains &&
  t.edges.all (fun e ↦ t.pool.contains e.2 && t.fixed.contains e.2 && (e.2+1)%e.1==0) &&
  (products (t.X+1) (generators [] (t.edges.map Prod.fst) t.pool t.height)).all
    (fun k ↦ !(eligible t (k-1)) || t.pool.contains (k-1)) &&
  decide (mass t.pool.toFinset.card t.X < 1 ∧ gain * abundance t.pool.toFinset < 2*(1-mass t.pool.toFinset.card t.X))

theorem impossible {P : Finset ℕ} (h : Sparse P) (t : Trial)
    (yes : t.fixed.toFinset ⊆ P) (no : Disjoint t.ban.toFinset P) (cert : accepts t=true) : False := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at cert
  obtain ⟨⟨⟨⟨⟨⟨x2,xcap⟩,height⟩,base⟩,edges⟩,closure⟩,room,gap⟩ := cert
  have parents (r) (hr : r ∈ t.edges.map Prod.fst) : ∃ m ∈ P, m ∈ t.pool ∧ r ∣ m+1 := by
    obtain ⟨⟨r',m⟩,mem,eq⟩ := List.mem_map.mp hr
    change r'=r at eq
    subst r'
    have check := List.all_eq_true.mp edges _ mem
    simp only [Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq] at check
    exact ⟨m,yes (List.mem_toFinset.mpr check.1.2),check.1.1,Nat.dvd_of_mod_eq_zero check.2⟩
  have req (q) (hq : q ∈ P) (_ : q ≤ t.X) (absent : q ∉ t.pool) : eligible t q = true := by
    have lo : 5057 ≤ q := by
      by_contra! v
      exact absent (by simpa using List.all_eq_true.mp base q (h.small q hq v))
    obtain ⟨pr,ne⟩ := h.primes q hq
    have odd : q%2=1 := by obtain ⟨k,hk⟩ := pr.odd_of_ne_two ne; omega
    have nb : q ∉ t.ban := fun mem ↦ Finset.disjoint_left.mp no (List.mem_toFinset.mpr mem) hq
    simp [eligible,lo,odd,h.residue q hq lo,nb,not_denied pr]
  have cov := h.close (fun q ↦ eligible t q = true) xcap height parents req
    (fun k hk _ good ↦ by simpa [good] using List.all_eq_true.mp closure k hk)
  exact (not_lt_of_ge (h.window t.X x2 xcap t.pool.toFinset (fun q hq b ↦ List.mem_toFinset.mpr (cov q hq b)) room)) gap

theorem excess {P A : Finset ℕ} (h : Sparse P) (mem : A ⊆ P) (higher : 2 < abundance A) : False :=
  (not_lt_of_ge (h.lower A mem)) higher

def Has (xs : List ℕ) (P : Finset ℕ) : Prop := ∀ q ∈ xs, q ∈ P
def Lacks (xs : List ℕ) (P : Finset ℕ) : Prop := ∀ q ∈ xs, q ∉ P

theorem yes_subset {xs : List ℕ} {P : Finset ℕ} (h : Has xs P) : xs.toFinset ⊆ P :=
  fun q hq ↦ h q (List.mem_toFinset.mp hq)

theorem no_disjoint {xs : List ℕ} {P : Finset ℕ} (h : Lacks xs P) : Disjoint xs.toFinset P :=
  Finset.disjoint_left.mpr fun _ hq ↦ h _ (List.mem_toFinset.mp hq)

theorem add_yes {xs : List ℕ} {P : Finset ℕ} {q : ℕ} (h : Has xs P) (inc : q ∈ P) : Has (q::xs) P := by
  intro r mem
  rcases List.mem_cons.mp mem with rfl | hr
  · exact inc
  · exact h r hr

theorem add_ban {xs : List ℕ} {P : Finset ℕ} {q : ℕ} (h : Lacks xs P) (no : q ∉ P) : Lacks (q::xs) P := by
  intro r mem
  rcases List.mem_cons.mp mem with rfl | hr
  · exact no
  · exact h r hr

end Erdos1052Eight

/- Finite abundance comparisons using explicit factors of rejected candidates. -/

namespace Erdos1052Eight
open Erdos1052Cutoff

set_option maxRecDepth 65536 in
theorem leaf_0 {P : Finset ℕ} (h : Sparse P) (yes : Has [8191,7933,3,5,7,19,31,223,607,3967] P) (_no : Lacks [] P) : False :=
  excess h (yes_subset yes) (by decide +kernel)

set_option maxRecDepth 65536 in
theorem leaf_1 {P : Finset ℕ} (h : Sparse P) (yes : Has [131071,63463,19423,7933,3,5,7,19,31,223,607,3967] P) (_no : Lacks [8191] P) : False :=
  excess h (yes_subset yes) (by decide +kernel)

set_option maxRecDepth 65536 in
theorem leaf_2 {P : Finset ℕ} (h : Sparse P) (yes : Has [155383,63463,19423,7933,3,5,7,19,31,223,607,3967] P) (_no : Lacks [131071,8191] P) : False :=
  excess h (yes_subset yes) (by decide +kernel)

private def t_3 : Trial := ⟨q8o,26,q8am,[155383,131071,8191],[3,5,7,19,31,223,607,3967,7933,19423,63463,524287,1048573,8662657,q8d,17325313],[(3,5),(5,19),(7,223),(19,607),(31,3967),(607,19423),(3967,7933),(7933,63463)],[5,7,11,13,17,31,47,97,2693]⟩

set_option maxRecDepth 65536 in
private theorem ok_3 : accepts t_3 = true := by decide +kernel

theorem leaf_3 {P : Finset ℕ} (h : Sparse P) (yes : Has q8am P) (no : Lacks [155383,131071,8191] P) : False :=
  impossible h t_3 (yes_subset yes) (no_disjoint no) ok_3

private def t_4 : Trial := ⟨q8o,26,[19423,7933,3,5,7,19,31,223,607,3967],[63463,8191],[3,5,7,19,31,223,607,3967,7933,19423,131071,155383,524287,1015423,1048573,4194271,8123383,8662657,q8d,17325313,q8b,q8q],[(3,5),(5,19),(7,223),(19,607),(31,3967),(607,19423),(3967,7933)],[5,7,11,13,17,23,31,43,47,53,71,89,97,991,2693]⟩

set_option maxRecDepth 65536 in
private theorem ok_4 : accepts t_4 = true := by decide +kernel

theorem leaf_4 {P : Finset ℕ} (h : Sparse P) (yes : Has [19423,7933,3,5,7,19,31,223,607,3967] P) (no : Lacks [63463,8191] P) : False :=
  impossible h t_4 (yes_subset yes) (no_disjoint no) ok_4

private def t_5 : Trial := ⟨1000000,19,[7933,3,5,7,19,31,223,607,3967],[19423,8191],[3,5,7,19,31,223,607,3967,7933,63463,131071,524287],[(3,5),(5,19),(7,223),(19,607),(31,3967),(3967,7933)],[5,7,11,13,17]⟩

set_option maxRecDepth 65536 in
private theorem ok_5 : accepts t_5 = true := by decide +kernel

theorem leaf_5 {P : Finset ℕ} (h : Sparse P) (yes : Has [7933,3,5,7,19,31,223,607,3967] P) (no : Lacks [19423,8191] P) : False :=
  impossible h t_5 (yes_subset yes) (no_disjoint no) ok_5

set_option maxRecDepth 65536 in
theorem leaf_6 {P : Finset ℕ} (h : Sparse P) (yes : Has [19423,16381,8191,3,5,7,19,31,223,607,3967] P) (_no : Lacks [7933] P) : False :=
  excess h (yes_subset yes) (by decide +kernel)

end Erdos1052Eight

/- Finite abundance comparisons using explicit factors of rejected candidates. -/

namespace Erdos1052Eight
open Erdos1052Cutoff

set_option maxRecDepth 65536 in
theorem leaf_7 {P : Finset ℕ} (h : Sparse P) (yes : Has [131071,126943,16381,8191,3,5,7,19,31,223,607,3967] P) (_no : Lacks [19423,7933] P) : False :=
  excess h (yes_subset yes) (by decide +kernel)

private def t_8 : Trial := ⟨10000000,23,q8al,[131071,19423,7933],[3,5,7,19,31,223,607,3967,8191,16381,126943,524287,1048573],[(3,5),(5,19),(7,223),(19,607),(31,3967),(3967,126943),(8191,16381)],[5,7,11,13,17,19,29,47,181,211,233]⟩

set_option maxRecDepth 65536 in
private theorem ok_8 : accepts t_8 = true := by decide +kernel

theorem leaf_8 {P : Finset ℕ} (h : Sparse P) (yes : Has q8al P) (no : Lacks [131071,19423,7933] P) : False :=
  impossible h t_8 (yes_subset yes) (no_disjoint no) ok_8

private def t_9 : Trial := ⟨q8o,26,[16381,8191,3,5,7,19,31,223,607,3967],[126943,19423,7933],[3,5,7,19,31,223,607,3967,8191,16381,131071,524287,1048573,1769281,2031103,4194271,7077127,14154247,16248823,q8d,17326207,19886533,28308493,33548287,q8b,56616991,q8q,69304831,77055007],[(3,5),(5,19),(7,223),(19,607),(31,3967),(8191,16381)],[5,7,11,13,17,19,23,29,31,43,47,71,181,197,233,397,5821]⟩

set_option maxRecDepth 65536 in
private theorem ok_9 : accepts t_9 = true := by decide +kernel

theorem leaf_9 {P : Finset ℕ} (h : Sparse P) (yes : Has [16381,8191,3,5,7,19,31,223,607,3967] P) (no : Lacks [126943,19423,7933] P) : False :=
  impossible h t_9 (yes_subset yes) (no_disjoint no) ok_9

set_option maxRecDepth 65536 in
theorem leaf_10 {P : Finset ℕ} (h : Sparse P) (yes : Has [262111,155383,131071,126943,19423,8191,3,5,7,19,31,223,607,3967] P) (_no : Lacks [16381,7933] P) : False :=
  excess h (yes_subset yes) (by decide +kernel)

set_option maxRecDepth 65536 in
theorem leaf_11 {P : Finset ℕ} (h : Sparse P) (yes : Has [1048447,524287,155383,131071,126943,19423,8191,3,5,7,19,31,223,607,3967] P) (_no : Lacks [262111,16381,7933] P) : False :=
  excess h (yes_subset yes) (by decide +kernel)

set_option maxRecDepth 65536 in
theorem leaf_12 {P : Finset ℕ} (h : Sparse P) (yes : Has [1048573,524287,155383,131071,126943,19423,8191,3,5,7,19,31,223,607,3967] P) (_no : Lacks [1048447,262111,16381,7933] P) : False :=
  excess h (yes_subset yes) (by decide +kernel)

set_option maxRecDepth 65536 in
theorem leaf_13 {P : Finset ℕ} (h : Sparse P) (yes : Has [q8d,q8a,4194271,524287,155383,131071,126943,19423,8191,3,5,7,19,31,223,607,3967] P) (_no : Lacks [1048573,1048447,262111,16381,7933] P) : False :=
  excess h (yes_subset yes) (by decide +kernel)

end Erdos1052Eight

/- Finite abundance comparisons using explicit factors of rejected candidates. -/

namespace Erdos1052Eight
open Erdos1052Cutoff

set_option maxRecDepth 65536 in
theorem leaf_14 {P : Finset ℕ} (h : Sparse P) (yes : Has [q8e,q8b,q8a,4194271,524287,155383,131071,126943,19423,8191,3,5,7,19,31,223,607,3967] P) (_no : Lacks [q8d,1048573,1048447,262111,16381,7933] P) : False :=
  excess h (yes_subset yes) (by decide +kernel)

set_option maxRecDepth 65536 in
theorem leaf_15 {P : Finset ℕ} (h : Sparse P) (yes : Has [q8f,q8h,q8c,q8b,q8a,4194271,524287,155383,131071,126943,19423,8191,3,5,7,19,31,223,607,3967] P) (_no : Lacks [q8e,q8d,1048573,1048447,262111,16381,7933] P) : False :=
  excess h (yes_subset yes) (by decide +kernel)

set_option maxRecDepth 65536 in
theorem leaf_16 {P : Finset ℕ} (h : Sparse P) (yes : Has [q8g,q8h,q8c,q8b,q8a,4194271,524287,155383,131071,126943,19423,8191,3,5,7,19,31,223,607,3967] P) (_no : Lacks [q8f,q8e,q8d,1048573,1048447,262111,16381,7933] P) : False :=
  excess h (yes_subset yes) (by decide +kernel)

set_option maxRecDepth 65536 in
theorem leaf_17 {P : Finset ℕ} (h : Sparse P) (yes : Has [q8i,q8h,q8c,q8b,q8a,4194271,524287,155383,131071,126943,19423,8191,3,5,7,19,31,223,607,3967] P) (_no : Lacks [q8g,q8f,q8e,q8d,1048573,1048447,262111,16381,7933] P) : False :=
  excess h (yes_subset yes) (by decide +kernel)

private def t_18 : Trial := ⟨2000000000000,40,[q8h,q8c,q8b,q8a,4194271,524287,155383,131071,126943,19423,8191,3,5,7,19,31,223,607,3967],[q8i,q8g,q8f,q8e,q8d,1048573,1048447,262111,16381,7933],[3,5,7,19,31,223,607,3967,8191,19423,126943,131071,155383,524287,4194271,q8a,q8b,q8c,q8h,478830393343],[(3,5),(5,19),(7,223),(19,607),(31,3967),(223,q8c),(607,19423),(3967,126943),(8191,q8c),(19423,155383),(126943,q8a),(131071,4194271),(4194271,q8b),(q8b,q8h)],[5,7,11,17,31,37,47,59,89,223,233,2239,3697,20897]⟩

set_option maxRecDepth 65536 in
private theorem ok_18 : accepts t_18 = true := by decide +kernel

theorem leaf_18 {P : Finset ℕ} (h : Sparse P) (yes : Has [q8h,q8c,q8b,q8a,4194271,524287,155383,131071,126943,19423,8191,3,5,7,19,31,223,607,3967] P) (no : Lacks [q8i,q8g,q8f,q8e,q8d,1048573,1048447,262111,16381,7933] P) : False :=
  impossible h t_18 (yes_subset yes) (no_disjoint no) ok_18

set_option maxRecDepth 65536 in
theorem leaf_19 {P : Finset ℕ} (h : Sparse P) (yes : Has [q8i,q8g,q8f,q8c,q8b,q8a,4194271,524287,155383,131071,126943,19423,8191,3,5,7,19,31,223,607,3967] P) (_no : Lacks [q8h,q8e,q8d,1048573,1048447,262111,16381,7933] P) : False :=
  excess h (yes_subset yes) (by decide +kernel)

private def t_20 : Trial := ⟨2000000000000,40,[q8g,q8f,q8c,q8b,q8a,4194271,524287,155383,131071,126943,19423,8191,3,5,7,19,31,223,607,3967],[q8i,q8h,q8e,q8d,1048573,1048447,262111,16381,7933],[3,5,7,19,31,223,607,3967,8191,19423,126943,131071,155383,524287,4194271,q8a,q8b,q8c,q8f,q8g,478830393343],[(3,5),(5,19),(7,223),(19,607),(31,3967),(223,q8c),(607,19423),(3967,126943),(8191,q8c),(19423,155383),(126943,q8a),(131071,4194271),(4194271,q8b),(q8a,q8f)],[5,7,11,13,17,31,37,47,59,79,89,223,233,9241,20897]⟩

set_option maxRecDepth 65536 in
private theorem ok_20 : accepts t_20 = true := by decide +kernel

theorem leaf_20 {P : Finset ℕ} (h : Sparse P) (yes : Has [q8g,q8f,q8c,q8b,q8a,4194271,524287,155383,131071,126943,19423,8191,3,5,7,19,31,223,607,3967] P) (no : Lacks [q8i,q8h,q8e,q8d,1048573,1048447,262111,16381,7933] P) : False :=
  impossible h t_20 (yes_subset yes) (no_disjoint no) ok_20

end Erdos1052Eight

/- Finite abundance comparisons using explicit factors of rejected candidates. -/

namespace Erdos1052Eight
open Erdos1052Cutoff

private def t_21 : Trial := ⟨200000000000,37,[q8f,q8c,q8b,q8a,4194271,524287,155383,131071,126943,19423,8191,3,5,7,19,31,223,607,3967],[q8g,q8h,q8e,q8d,1048573,1048447,262111,16381,7933],[3,5,7,19,31,223,607,3967,8191,19423,126943,131071,155383,524287,4194271,q8a,q8b,q8c,q8f,q8i],[(3,5),(5,19),(7,223),(19,607),(31,3967),(223,q8c),(607,19423),(3967,126943),(8191,q8c),(19423,155383),(126943,q8a),(131071,4194271),(4194271,q8b),(q8a,q8f)],[5,7,11,17,31,37,47,59,89,223,233,281,20897]⟩

set_option maxRecDepth 65536 in
private theorem ok_21 : accepts t_21 = true := by decide +kernel

theorem leaf_21 {P : Finset ℕ} (h : Sparse P) (yes : Has [q8f,q8c,q8b,q8a,4194271,524287,155383,131071,126943,19423,8191,3,5,7,19,31,223,607,3967] P) (no : Lacks [q8g,q8h,q8e,q8d,1048573,1048447,262111,16381,7933] P) : False :=
  impossible h t_21 (yes_subset yes) (no_disjoint no) ok_21

private def t_22 : Trial := ⟨200000000000,37,[q8c,q8b,q8a,4194271,524287,155383,131071,126943,19423,8191,3,5,7,19,31,223,607,3967],[q8f,q8h,q8e,q8d,1048573,1048447,262111,16381,7933],[3,5,7,19,31,223,607,3967,8191,19423,126943,131071,155383,524287,4194271,q8a,q8b,q8c,q8g,q8i],[(3,5),(5,19),(7,223),(19,607),(31,3967),(223,q8c),(607,19423),(3967,126943),(8191,q8c),(19423,155383),(126943,q8a),(131071,4194271),(4194271,q8b)],[5,7,17,31,37,47,59,89,223,233,281,2239,9241,20897]⟩

set_option maxRecDepth 65536 in
private theorem ok_22 : accepts t_22 = true := by decide +kernel

theorem leaf_22 {P : Finset ℕ} (h : Sparse P) (yes : Has [q8c,q8b,q8a,4194271,524287,155383,131071,126943,19423,8191,3,5,7,19,31,223,607,3967] P) (no : Lacks [q8f,q8h,q8e,q8d,1048573,1048447,262111,16381,7933] P) : False :=
  impossible h t_22 (yes_subset yes) (no_disjoint no) ok_22

private def t_23 : Trial := ⟨100000000000,36,[q8b,q8a,4194271,524287,155383,131071,126943,19423,8191,3,5,7,19,31,223,607,3967],[q8c,q8e,q8d,1048573,1048447,262111,16381,7933],[3,5,7,19,31,223,607,3967,8191,19423,126943,131071,155383,524287,4194271,q8a,q8b,q8h,1108813087,q8f,q8g,q8i,59860992511],[(3,5),(5,19),(7,223),(19,607),(31,3967),(607,19423),(3967,126943),(19423,155383),(126943,q8a),(131071,4194271),(4194271,q8b)],[5,7,11,13,17,19,23,31,37,47,59,73,89,107,113,227,233,281,439,1447,1531,2239,9241,19379,20897,28201,33601,51361]⟩

set_option maxRecDepth 65536 in
private theorem ok_23 : accepts t_23 = true := by decide +kernel

theorem leaf_23 {P : Finset ℕ} (h : Sparse P) (yes : Has [q8b,q8a,4194271,524287,155383,131071,126943,19423,8191,3,5,7,19,31,223,607,3967] P) (no : Lacks [q8c,q8e,q8d,1048573,1048447,262111,16381,7933] P) : False :=
  impossible h t_23 (yes_subset yes) (no_disjoint no) ok_23

private def t_24 : Trial := ⟨10000000000,33,[q8a,4194271,524287,155383,131071,126943,19423,8191,3,5,7,19,31,223,607,3967],[q8b,q8d,1048573,1048447,262111,16381,7933],[3,5,7,19,31,223,607,3967,8191,19423,126943,131071,155383,524287,4194271,q8a,q8e,q8c,1108813087,q8f,q8g,q8i],[(3,5),(5,19),(7,223),(19,607),(31,3967),(607,19423),(3967,126943),(19423,155383),(126943,q8a),(131071,4194271)],[5,7,11,13,17,19,23,31,37,43,47,59,89,107,113,229,233,383,1447,1531,2239,9241,19379,33601]⟩

set_option maxRecDepth 65536 in
private theorem ok_24 : accepts t_24 = true := by decide +kernel

theorem leaf_24 {P : Finset ℕ} (h : Sparse P) (yes : Has [q8a,4194271,524287,155383,131071,126943,19423,8191,3,5,7,19,31,223,607,3967] P) (no : Lacks [q8b,q8d,1048573,1048447,262111,16381,7933] P) : False :=
  impossible h t_24 (yes_subset yes) (no_disjoint no) ok_24

set_option maxRecDepth 65536 in
theorem leaf_25 {P : Finset ℕ} (h : Sparse P) (yes : Has [q8e,q8b,q8d,4194271,524287,155383,131071,126943,19423,8191,3,5,7,19,31,223,607,3967] P) (_no : Lacks [q8a,1048573,1048447,262111,16381,7933] P) : False :=
  excess h (yes_subset yes) (by decide +kernel)

set_option maxRecDepth 65536 in
theorem leaf_26 {P : Finset ℕ} (h : Sparse P) (yes : Has [q8k,q8c,q8b,q8d,4194271,524287,155383,131071,126943,19423,8191,3,5,7,19,31,223,607,3967] P) (_no : Lacks [q8e,q8a,1048573,1048447,262111,16381,7933] P) : False :=
  excess h (yes_subset yes) (by decide +kernel)

private def t_27 : Trial := ⟨100000000000,36,[q8c,q8b,q8d,4194271,524287,155383,131071,126943,19423,8191,3,5,7,19,31,223,607,3967],[q8k,q8e,q8a,1048573,1048447,262111,16381,7933],[3,5,7,19,31,223,607,3967,8191,19423,126943,131071,155383,524287,4194271,q8d,q8b,q8c,q8h,q8g,4159668223,q8i,39449568337],[(3,5),(5,19),(7,223),(19,607),(31,3967),(223,q8c),(607,19423),(3967,126943),(8191,q8c),(19423,155383),(131071,4194271),(524287,q8d),(4194271,q8b)],[5,7,11,17,19,31,37,47,89,211,233,281,9241,33773,80909]⟩

set_option maxRecDepth 65536 in
private theorem ok_27 : accepts t_27 = true := by decide +kernel

theorem leaf_27 {P : Finset ℕ} (h : Sparse P) (yes : Has [q8c,q8b,q8d,4194271,524287,155383,131071,126943,19423,8191,3,5,7,19,31,223,607,3967] P) (no : Lacks [q8k,q8e,q8a,1048573,1048447,262111,16381,7933] P) : False :=
  impossible h t_27 (yes_subset yes) (no_disjoint no) ok_27

end Erdos1052Eight

/- Finite abundance comparisons using explicit factors of rejected candidates. -/

namespace Erdos1052Eight
open Erdos1052Cutoff

private def t_28 : Trial := ⟨200000000000,37,[q8b,q8d,4194271,524287,155383,131071,126943,19423,8191,3,5,7,19,31,223,607,3967],[q8c,q8e,q8a,1048573,1048447,262111,16381,7933],[3,5,7,19,31,223,607,3967,8191,19423,126943,131071,155383,524287,4194271,q8d,q8b,q8k,q8h,1108813087,q8g,4159668223,q8i,33277345663,39449568337,119721977887],[(3,5),(5,19),(7,223),(19,607),(31,3967),(607,19423),(3967,126943),(19423,155383),(131071,4194271),(524287,q8d),(4194271,q8b)],[5,7,11,13,17,19,23,31,37,47,53,59,89,197,211,223,227,233,281,439,1439,1531,3041,4021,9241,11903,19379,28201,33601,33773,80909]⟩

set_option maxRecDepth 65536 in
private theorem ok_28 : accepts t_28 = true := by decide +kernel

theorem leaf_28 {P : Finset ℕ} (h : Sparse P) (yes : Has [q8b,q8d,4194271,524287,155383,131071,126943,19423,8191,3,5,7,19,31,223,607,3967] P) (no : Lacks [q8c,q8e,q8a,1048573,1048447,262111,16381,7933] P) : False :=
  impossible h t_28 (yes_subset yes) (no_disjoint no) ok_28

private def t_29 : Trial := ⟨10000000000,33,[q8d,4194271,524287,155383,131071,126943,19423,8191,3,5,7,19,31,223,607,3967],[q8b,q8a,1048573,1048447,262111,16381,7933],[3,5,7,19,31,223,607,3967,8191,19423,126943,131071,155383,524287,4194271,q8d,q8e,q8c,q8k,1108813087,q8g,4159668223,q8i],[(3,5),(5,19),(7,223),(19,607),(31,3967),(607,19423),(3967,126943),(19423,155383),(131071,4194271),(524287,q8d)],[5,7,11,13,17,19,23,31,37,43,47,53,59,89,197,211,229,233,383,1531,3041,4021,9241,19379,33601]⟩

set_option maxRecDepth 65536 in
private theorem ok_29 : accepts t_29 = true := by decide +kernel

theorem leaf_29 {P : Finset ℕ} (h : Sparse P) (yes : Has [q8d,4194271,524287,155383,131071,126943,19423,8191,3,5,7,19,31,223,607,3967] P) (no : Lacks [q8b,q8a,1048573,1048447,262111,16381,7933] P) : False :=
  impossible h t_29 (yes_subset yes) (no_disjoint no) ok_29

private def t_30 : Trial := ⟨1000000000,29,q8t,[q8d,q8a,1048573,1048447,262111,16381,7933],[3,5,7,19,31,223,607,3967,8191,19423,126943,131071,155383,524287,4194271,q8b,q8e,q8c,q8k],[(3,5),(5,19),(7,223),(19,607),(31,3967),(607,19423),(3967,126943),(19423,155383),(131071,4194271)],[5,7,11,13,17,23,31,37,47,59,89,113,211,229,233,1531,3041]⟩

set_option maxRecDepth 65536 in
private theorem ok_30 : accepts t_30 = true := by decide +kernel

theorem leaf_30 {P : Finset ℕ} (h : Sparse P) (yes : Has q8t P) (no : Lacks [q8d,q8a,1048573,1048447,262111,16381,7933] P) : False :=
  impossible h t_30 (yes_subset yes) (no_disjoint no) ok_30

private def t_31 : Trial := ⟨1000000000,29,q8x,q8an,[3,5,7,19,31,223,607,3967,8191,19423,126943,131071,155383,524287,q8a,q8d,q8q,q8e,q8c,q8k,536866807],q8j,[5,7,11,13,17,19,23,31,37,47,59,71,89,113,211,233,1531,2239,3041]⟩

set_option maxRecDepth 65536 in
private theorem ok_31 : accepts t_31 = true := by decide +kernel

theorem leaf_31 {P : Finset ℕ} (h : Sparse P) (yes : Has q8x P) (no : Lacks q8an P) : False :=
  impossible h t_31 (yes_subset yes) (no_disjoint no) ok_31

private def t_32 : Trial := ⟨q8o,26,q8ad,[524287,262111,16381,7933],[3,5,7,19,31,223,607,3967,8191,19423,126943,131071,155383,1048447,2096893,4194271,q8a,q8b,q8q],q8j,[5,7,11,13,17,23,29,31,37,47,59,71,89,211,1531]⟩

set_option maxRecDepth 65536 in
private theorem ok_32 : accepts t_32 = true := by decide +kernel

theorem leaf_32 {P : Finset ℕ} (h : Sparse P) (yes : Has q8ad P) (no : Lacks [524287,262111,16381,7933] P) : False :=
  impossible h t_32 (yes_subset yes) (no_disjoint no) ok_32

set_option maxRecDepth 65536 in
theorem leaf_33 {P : Finset ℕ} (h : Sparse P) (yes : Has [4194271,1048573,524287,524221,262111,131071,126943,19423,8191,3,5,7,19,31,223,607,3967] P) (_no : Lacks [155383,16381,7933] P) : False :=
  excess h (yes_subset yes) (by decide +kernel)

set_option maxRecDepth 65536 in
theorem leaf_34 {P : Finset ℕ} (h : Sparse P) (yes : Has [8662657,1048573,524287,524221,262111,131071,126943,19423,8191,3,5,7,19,31,223,607,3967] P) (_no : Lacks [4194271,155383,16381,7933] P) : False :=
  excess h (yes_subset yes) (by decide +kernel)

end Erdos1052Eight

/- Finite abundance comparisons using explicit factors of rejected candidates. -/

namespace Erdos1052Eight
open Erdos1052Cutoff

private def t_35 : Trial := ⟨100000000000,36,[q8a,1048573,524287,524221,262111,131071,126943,19423,8191,3,5,7,19,31,223,607,3967],[8662657,4194271,155383,16381,7933],[3,5,7,19,31,223,607,3967,8191,19423,126943,131071,262111,524221,524287,1048573,q8a,q8q,q8e,536866807,554410111,636452863,q8f,2147477503,q8g,7482616927,68718952447],[(3,5),(5,19),(7,223),(19,607),(31,3967),(607,19423),(3967,126943),(8191,262111),(126943,q8a),(262111,524221),(524287,1048573)],[5,7,11,13,17,19,29,31,37,41,43,47,59,61,71,73,97,233,439,761,1447,2239,2693,3623,6917,8941,9241,27823,51361,115831]⟩

set_option maxRecDepth 65536 in
private theorem ok_35 : accepts t_35 = true := by decide +kernel

theorem leaf_35 {P : Finset ℕ} (h : Sparse P) (yes : Has [q8a,1048573,524287,524221,262111,131071,126943,19423,8191,3,5,7,19,31,223,607,3967] P) (no : Lacks [8662657,4194271,155383,16381,7933] P) : False :=
  impossible h t_35 (yes_subset yes) (no_disjoint no) ok_35

private def t_36 : Trial := ⟨1000000000,29,q8s,[q8a,8662657,4194271,155383,16381,7933],[3,5,7,19,31,223,607,3967,8191,19423,126943,131071,262111,524221,524287,1048573,q8q,q8e,q8k,536866807,554410111,636452863],[(3,5),(5,19),(7,223),(19,607),(31,3967),(607,19423),(3967,126943),(8191,262111),(262111,524221),(524287,1048573)],[5,7,11,13,17,29,31,41,47,59,71,97,211,233,1447,2693,3041]⟩

set_option maxRecDepth 65536 in
private theorem ok_36 : accepts t_36 = true := by decide +kernel

theorem leaf_36 {P : Finset ℕ} (h : Sparse P) (yes : Has q8s P) (no : Lacks [q8a,8662657,4194271,155383,16381,7933] P) : False :=
  impossible h t_36 (yes_subset yes) (no_disjoint no) ok_36

private def t_37 : Trial := ⟨1000000000,29,q8v,[1048573,155383,16381,7933],[3,5,7,19,31,223,607,3967,8191,19423,126943,131071,262111,524221,524287,4194271,8662657,q8a,q8d,17325313,q8b,q8q,q8e,q8k,277205023,536866807,554410111,636452863],q8m,[5,7,11,13,17,19,29,31,41,47,59,71,97,113,211,229,233,1447,2239,2693,3041]⟩

set_option maxRecDepth 65536 in
private theorem ok_37 : accepts t_37 = true := by decide +kernel

theorem leaf_37 {P : Finset ℕ} (h : Sparse P) (yes : Has q8v P) (no : Lacks [1048573,155383,16381,7933] P) : False :=
  impossible h t_37 (yes_subset yes) (no_disjoint no) ok_37

private def t_38 : Trial := ⟨q8o,26,q8z,[524287,155383,16381,7933],[3,5,7,19,31,223,607,3967,8191,19423,126943,131071,262111,524221,4194271,8662657,q8a,17325313,q8b,q8q],q8m,[5,7,11,13,17,29,31,41,47,59,71,97,211,1447,2693]⟩

set_option maxRecDepth 65536 in
private theorem ok_38 : accepts t_38 = true := by decide +kernel

theorem leaf_38 {P : Finset ℕ} (h : Sparse P) (yes : Has q8z P) (no : Lacks [524287,155383,16381,7933] P) : False :=
  impossible h t_38 (yes_subset yes) (no_disjoint no) ok_38

private def t_39 : Trial := ⟨q8o,26,q8ac,[524221,155383,16381,7933],[3,5,7,19,31,223,607,3967,8191,19423,126943,131071,262111,524287,1048573,4194271,8662657,q8a,q8d,17325313,q8b,q8q],[(3,5),(5,19),(7,223),(19,607),(31,3967),(607,19423),(3967,126943),(8191,262111)],[5,7,11,13,17,31,47,59,71,97,137,211,761,2693]⟩

set_option maxRecDepth 65536 in
private theorem ok_39 : accepts t_39 = true := by decide +kernel

theorem leaf_39 {P : Finset ℕ} (h : Sparse P) (yes : Has q8ac P) (no : Lacks [524221,155383,16381,7933] P) : False :=
  impossible h t_39 (yes_subset yes) (no_disjoint no) ok_39

private def t_40 : Trial := ⟨q8o,26,q8ah,[262111,155383,16381,7933],[3,5,7,19,31,223,607,3967,8191,19423,126943,131071,524287,1048447,1048573,2096893,4194271,8662657,q8a,q8d,17325313,q8b,q8q],q8w,[5,7,11,13,17,29,31,37,47,59,71,97,211,1531,2693]⟩

set_option maxRecDepth 65536 in
private theorem ok_40 : accepts t_40 = true := by decide +kernel

theorem leaf_40 {P : Finset ℕ} (h : Sparse P) (yes : Has q8ah P) (no : Lacks [262111,155383,16381,7933] P) : False :=
  impossible h t_40 (yes_subset yes) (no_disjoint no) ok_40

private def t_41 : Trial := ⟨q8o,26,q8ab,[131071,16381,7933],[3,5,7,19,31,223,607,3967,8191,19423,126943,155383,262111,524221,524287,1048573,q8a,q8d],[(3,5),(5,19),(7,223),(19,607),(31,3967),(607,19423),(3967,126943),(8191,262111),(19423,155383)],[5,7,13,17,23,29,31,41,47,59,89,137,211,761,1447]⟩

set_option maxRecDepth 65536 in
private theorem ok_41 : accepts t_41 = true := by decide +kernel

theorem leaf_41 {P : Finset ℕ} (h : Sparse P) (yes : Has q8ab P) (no : Lacks [131071,16381,7933] P) : False :=
  impossible h t_41 (yes_subset yes) (no_disjoint no) ok_41

end Erdos1052Eight

/- Finite abundance comparisons using explicit factors of rejected candidates. -/

namespace Erdos1052Eight
open Erdos1052Cutoff

private def t_42 : Trial := ⟨10000000,23,q8ag,[262111,131071,16381,7933],[3,5,7,19,31,223,607,3967,8191,19423,126943,155383,524287,1048447,1048573,2096893],q8j,[5,7,13,17,47,89,211]⟩

set_option maxRecDepth 65536 in
private theorem ok_42 : accepts t_42 = true := by decide +kernel

theorem leaf_42 {P : Finset ℕ} (h : Sparse P) (yes : Has q8ag P) (no : Lacks [262111,131071,16381,7933] P) : False :=
  impossible h t_42 (yes_subset yes) (no_disjoint no) ok_42

private def t_43 : Trial := ⟨10000000,23,q8ak,[155383,131071,16381,7933],[3,5,7,19,31,223,607,3967,8191,19423,126943,262111,524221,524287,1048447,1048573,2096893,8662657],q8w,[5,7,11,13,17,41,47,137,211]⟩

set_option maxRecDepth 65536 in
private theorem ok_43 : accepts t_43 = true := by decide +kernel

theorem leaf_43 {P : Finset ℕ} (h : Sparse P) (yes : Has q8ak P) (no : Lacks [155383,131071,16381,7933] P) : False :=
  impossible h t_43 (yes_subset yes) (no_disjoint no) ok_43

private def t_44 : Trial := ⟨q8o,26,q8n,[126943,16381,7933],[3,5,7,19,31,223,607,3967,8191,19423,131071,155383,262111,524221,524287,1048573,1769281,4194271,14154247,28308493,q8b,56616991,q8q],[(3,5),(5,19),(7,223),(19,607),(31,3967),(223,1769281),(607,19423),(3967,1769281),(8191,262111),(19423,155383),(262111,524221),(524287,1048573)],[5,7,11,13,17,29,31,41,47,71,89,1447]⟩

set_option maxRecDepth 65536 in
private theorem ok_44 : accepts t_44 = true := by decide +kernel

theorem leaf_44 {P : Finset ℕ} (h : Sparse P) (yes : Has q8n P) (no : Lacks [126943,16381,7933] P) : False :=
  impossible h t_44 (yes_subset yes) (no_disjoint no) ok_44

private def t_45 : Trial := ⟨q8o,26,q8r,[1769281,126943,16381,7933],[3,5,7,19,31,223,607,3967,8191,19423,131071,155383,262111,524221,524287,1048573,2031103,4194271,7077127,16248823,q8b,q8q],[(3,5),(5,19),(7,223),(19,607),(31,3967),(607,19423),(8191,262111),(19423,155383),(262111,524221),(524287,1048573)],q8p⟩

set_option maxRecDepth 65536 in
private theorem ok_45 : accepts t_45 = true := by decide +kernel

theorem leaf_45 {P : Finset ℕ} (h : Sparse P) (yes : Has q8r P) (no : Lacks [1769281,126943,16381,7933] P) : False :=
  impossible h t_45 (yes_subset yes) (no_disjoint no) ok_45

private def t_46 : Trial := ⟨q8o,26,q8u,[1048573,126943,16381,7933],[3,5,7,19,31,223,607,3967,8191,19423,131071,155383,262111,524221,524287,1769281,2031103,4194271,7077127,14154247,16248823,q8d,28308493,q8b,56616991,q8q],q8l,q8p⟩

set_option maxRecDepth 65536 in
private theorem ok_46 : accepts t_46 = true := by decide +kernel

theorem leaf_46 {P : Finset ℕ} (h : Sparse P) (yes : Has q8u P) (no : Lacks [1048573,126943,16381,7933] P) : False :=
  impossible h t_46 (yes_subset yes) (no_disjoint no) ok_46

private def t_47 : Trial := ⟨q8o,26,q8y,[524287,126943,16381,7933],[3,5,7,19,31,223,607,3967,8191,19423,131071,155383,262111,524221,1769281,2031103,4194271,7077127,14154247,16248823,28308493,q8b,56616991,q8q],q8l,q8p⟩

set_option maxRecDepth 65536 in
private theorem ok_47 : accepts t_47 = true := by decide +kernel

theorem leaf_47 {P : Finset ℕ} (h : Sparse P) (yes : Has q8y P) (no : Lacks [524287,126943,16381,7933] P) : False :=
  impossible h t_47 (yes_subset yes) (no_disjoint no) ok_47

private def t_48 : Trial := ⟨q8o,26,q8aa,[524221,126943,16381,7933],[3,5,7,19,31,223,607,3967,8191,19423,131071,155383,262111,524287,1048573,1769281,2031103,4194271,7077127,14154247,16248823,q8d,28308493,q8b,56616991,q8q],[(3,5),(5,19),(7,223),(19,607),(31,3967),(607,19423),(8191,262111),(19423,155383)],[5,7,11,13,17,23,31,47,71,89,137,197,761]⟩

set_option maxRecDepth 65536 in
private theorem ok_48 : accepts t_48 = true := by decide +kernel

theorem leaf_48 {P : Finset ℕ} (h : Sparse P) (yes : Has q8aa P) (no : Lacks [524221,126943,16381,7933] P) : False :=
  impossible h t_48 (yes_subset yes) (no_disjoint no) ok_48

end Erdos1052Eight

/- Finite abundance comparisons using explicit factors of rejected candidates. -/

namespace Erdos1052Eight
open Erdos1052Cutoff

private def t_49 : Trial := ⟨q8o,26,q8af,[262111,126943,16381,7933],[3,5,7,19,31,223,607,3967,8191,19423,131071,155383,524287,1048447,1048573,1769281,2031103,2096893,4194271,7077127,14154247,16248823,q8d,28308493,q8b,56616991,q8q],[(3,5),(5,19),(7,223),(19,607),(31,3967),(607,19423),(19423,155383)],[5,7,11,13,17,23,29,31,37,47,71,89,149,197,1531]⟩

set_option maxRecDepth 65536 in
private theorem ok_49 : accepts t_49 = true := by decide +kernel

theorem leaf_49 {P : Finset ℕ} (h : Sparse P) (yes : Has q8af P) (no : Lacks [262111,126943,16381,7933] P) : False :=
  impossible h t_49 (yes_subset yes) (no_disjoint no) ok_49

private def t_50 : Trial := ⟨q8o,26,q8aj,[155383,126943,16381,7933],[3,5,7,19,31,223,607,3967,8191,19423,131071,262111,524221,524287,1048447,1048573,1769281,2031103,2096893,4194271,7077127,8662657,14154247,16248823,q8d,17325313,28308493,q8b,56616991,q8q],q8ae,[5,7,11,13,17,29,31,37,41,47,71,97,137,149,197,761,1447,1531,2693]⟩

set_option maxRecDepth 65536 in
private theorem ok_50 : accepts t_50 = true := by decide +kernel

theorem leaf_50 {P : Finset ℕ} (h : Sparse P) (yes : Has q8aj P) (no : Lacks [155383,126943,16381,7933] P) : False :=
  impossible h t_50 (yes_subset yes) (no_disjoint no) ok_50

private def t_51 : Trial := ⟨10000000,23,[19423,8191,3,5,7,19,31,223,607,3967],[131071,126943,16381,7933],[3,5,7,19,31,223,607,3967,8191,19423,155383,262111,524221,524287,1048447,1048573,1769281,2031103,2096893,7077127,8662657],q8ae,[5,7,11,13,17,41,47,89,137]⟩

set_option maxRecDepth 65536 in
private theorem ok_51 : accepts t_51 = true := by decide +kernel

theorem leaf_51 {P : Finset ℕ} (h : Sparse P) (yes : Has [19423,8191,3,5,7,19,31,223,607,3967] P) (no : Lacks [131071,126943,16381,7933] P) : False :=
  impossible h t_51 (yes_subset yes) (no_disjoint no) ok_51

private def t_52 : Trial := ⟨1000000,19,[8191,3,5,7,19,31,223,607,3967],[19423,16381,7933],[3,5,7,19,31,223,607,3967,8191,126943,131071,262111,524221,524287],q8ao,[5,7,11,13,17]⟩

set_option maxRecDepth 65536 in
private theorem ok_52 : accepts t_52 = true := by decide +kernel

theorem leaf_52 {P : Finset ℕ} (h : Sparse P) (yes : Has [8191,3,5,7,19,31,223,607,3967] P) (no : Lacks [19423,16381,7933] P) : False :=
  impossible h t_52 (yes_subset yes) (no_disjoint no) ok_52

private def t_53 : Trial := ⟨1000000,19,q8ai,[8191,7933],[3,5,7,19,31,223,607,3967,19423,126943,131071,155383,524287],q8ao,[5,7,11,13,17]⟩

set_option maxRecDepth 65536 in
private theorem ok_53 : accepts t_53 = true := by decide +kernel

theorem leaf_53 {P : Finset ℕ} (h : Sparse P) (yes : Has q8ai P) (no : Lacks [8191,7933] P) : False :=
  impossible h t_53 (yes_subset yes) (no_disjoint no) ok_53

end Erdos1052Eight

/- Every possible selection of the indicated low simple primes fails a window. -/

namespace Erdos1052Eight

theorem no_sparse {P : Finset ℕ} (h : Sparse P) : False := by
  have a0 : Has anchors P := h.always
  have b0 : Lacks [] P := by simp [Lacks]
  by_cases h7933 : 7933 ∈ P
  · have a7933 := add_yes a0 h7933
    by_cases h8191 : 8191 ∈ P
    · have a8191 := add_yes a7933 h8191
      exact leaf_0 h a8191 b0
    · have b8191 := add_ban b0 h8191
      by_cases h19423 : 19423 ∈ P
      · have a19423 := add_yes a7933 h19423
        by_cases h63463 : 63463 ∈ P
        · have a63463 := add_yes a19423 h63463
          by_cases h131071 : 131071 ∈ P
          · have a131071 := add_yes a63463 h131071
            exact leaf_1 h a131071 b8191
          · have b131071 := add_ban b8191 h131071
            by_cases h155383 : 155383 ∈ P
            · have a155383 := add_yes a63463 h155383
              exact leaf_2 h a155383 b131071
            · have b155383 := add_ban b131071 h155383
              exact leaf_3 h a63463 b155383
        · have b63463 := add_ban b8191 h63463
          exact leaf_4 h a19423 b63463
      · have b19423 := add_ban b8191 h19423
        exact leaf_5 h a7933 b19423
  · have b7933 := add_ban b0 h7933
    by_cases h8191 : 8191 ∈ P
    · have a8191 := add_yes a0 h8191
      by_cases h16381 : 16381 ∈ P
      · have a16381 := add_yes a8191 h16381
        by_cases h19423 : 19423 ∈ P
        · have a19423 := add_yes a16381 h19423
          exact leaf_6 h a19423 b7933
        · have b19423 := add_ban b7933 h19423
          by_cases h126943 : 126943 ∈ P
          · have a126943 := add_yes a16381 h126943
            by_cases h131071 : 131071 ∈ P
            · have a131071 := add_yes a126943 h131071
              exact leaf_7 h a131071 b19423
            · have b131071 := add_ban b19423 h131071
              exact leaf_8 h a126943 b131071
          · have b126943 := add_ban b19423 h126943
            exact leaf_9 h a16381 b126943
      · have b16381 := add_ban b7933 h16381
        by_cases h19423 : 19423 ∈ P
        · have a19423 := add_yes a8191 h19423
          by_cases h126943 : 126943 ∈ P
          · have a126943 := add_yes a19423 h126943
            by_cases h131071 : 131071 ∈ P
            · have a131071 := add_yes a126943 h131071
              by_cases h155383 : 155383 ∈ P
              · have a155383 := add_yes a131071 h155383
                by_cases h262111 : 262111 ∈ P
                · have a262111 := add_yes a155383 h262111
                  exact leaf_10 h a262111 b16381
                · have b262111 := add_ban b16381 h262111
                  by_cases h524287 : 524287 ∈ P
                  · have a524287 := add_yes a155383 h524287
                    by_cases h1048447 : 1048447 ∈ P
                    · have a1048447 := add_yes a524287 h1048447
                      exact leaf_11 h a1048447 b262111
                    · have b1048447 := add_ban b262111 h1048447
                      by_cases h1048573 : 1048573 ∈ P
                      · have a1048573 := add_yes a524287 h1048573
                        exact leaf_12 h a1048573 b1048447
                      · have b1048573 := add_ban b1048447 h1048573
                        by_cases h4194271 : 4194271 ∈ P
                        · have a4194271 := add_yes a524287 h4194271
                          by_cases h16248703 : q8a ∈ P
                          · have a16248703 := add_yes a4194271 h16248703
                            by_cases h16777183 : q8d ∈ P
                            · have a16777183 := add_yes a16248703 h16777183
                              exact leaf_13 h a16777183 b1048573
                            · have b16777183 := add_ban b1048573 h16777183
                              by_cases h33554167 : q8b ∈ P
                              · have a33554167 := add_yes a16248703 h33554167
                                by_cases h116916223 : q8e ∈ P
                                · have a116916223 := add_yes a33554167 h116916223
                                  exact leaf_14 h a116916223 b16777183
                                · have b116916223 := add_ban b16777183 h116916223
                                  by_cases h233803903 : q8c ∈ P
                                  · have a233803903 := add_yes a33554167 h233803903
                                    by_cases h1073733343 : q8h ∈ P
                                    · have a1073733343 := add_yes a233803903 h1073733343
                                      by_cases h2079833983 : q8f ∈ P
                                      · have a2079833983 := add_yes a1073733343 h2079833983
                                        exact leaf_15 h a2079833983 b116916223
                                      · have b2079833983 := add_ban b116916223 h2079833983
                                        by_cases h2147483647 : q8g ∈ P
                                        · have a2147483647 := add_yes a1073733343 h2147483647
                                          exact leaf_16 h a2147483647 b2079833983
                                        · have b2147483647 := add_ban b2079833983 h2147483647
                                          by_cases h5091590143 : q8i ∈ P
                                          · have a5091590143 := add_yes a1073733343 h5091590143
                                            exact leaf_17 h a5091590143 b2147483647
                                          · have b5091590143 := add_ban b2147483647 h5091590143
                                            exact leaf_18 h a1073733343 b5091590143
                                    · have b1073733343 := add_ban b116916223 h1073733343
                                      by_cases h2079833983 : q8f ∈ P
                                      · have a2079833983 := add_yes a233803903 h2079833983
                                        by_cases h2147483647 : q8g ∈ P
                                        · have a2147483647 := add_yes a2079833983 h2147483647
                                          by_cases h5091590143 : q8i ∈ P
                                          · have a5091590143 := add_yes a2147483647 h5091590143
                                            exact leaf_19 h a5091590143 b1073733343
                                          · have b5091590143 := add_ban b1073733343 h5091590143
                                            exact leaf_20 h a2147483647 b5091590143
                                        · have b2147483647 := add_ban b1073733343 h2147483647
                                          exact leaf_21 h a2079833983 b2147483647
                                      · have b2079833983 := add_ban b1073733343 h2079833983
                                        exact leaf_22 h a233803903 b2079833983
                                  · have b233803903 := add_ban b116916223 h233803903
                                    exact leaf_23 h a33554167 b233803903
                              · have b33554167 := add_ban b16777183 h33554167
                                exact leaf_24 h a16248703 b33554167
                          · have b16248703 := add_ban b1048573 h16248703
                            by_cases h16777183 : q8d ∈ P
                            · have a16777183 := add_yes a4194271 h16777183
                              by_cases h33554167 : q8b ∈ P
                              · have a33554167 := add_yes a16777183 h33554167
                                by_cases h116916223 : q8e ∈ P
                                · have a116916223 := add_yes a33554167 h116916223
                                  exact leaf_25 h a116916223 b16248703
                                · have b116916223 := add_ban b16248703 h116916223
                                  by_cases h233803903 : q8c ∈ P
                                  · have a233803903 := add_yes a33554167 h233803903
                                    by_cases h259979263 : q8k ∈ P
                                    · have a259979263 := add_yes a233803903 h259979263
                                      exact leaf_26 h a259979263 b116916223
                                    · have b259979263 := add_ban b116916223 h259979263
                                      exact leaf_27 h a233803903 b259979263
                                  · have b233803903 := add_ban b116916223 h233803903
                                    exact leaf_28 h a33554167 b233803903
                              · have b33554167 := add_ban b16248703 h33554167
                                exact leaf_29 h a16777183 b33554167
                            · have b16777183 := add_ban b16248703 h16777183
                              exact leaf_30 h a4194271 b16777183
                        · have b4194271 := add_ban b1048573 h4194271
                          exact leaf_31 h a524287 b4194271
                  · have b524287 := add_ban b262111 h524287
                    exact leaf_32 h a155383 b524287
              · have b155383 := add_ban b16381 h155383
                by_cases h262111 : 262111 ∈ P
                · have a262111 := add_yes a131071 h262111
                  by_cases h524221 : 524221 ∈ P
                  · have a524221 := add_yes a262111 h524221
                    by_cases h524287 : 524287 ∈ P
                    · have a524287 := add_yes a524221 h524287
                      by_cases h1048573 : 1048573 ∈ P
                      · have a1048573 := add_yes a524287 h1048573
                        by_cases h4194271 : 4194271 ∈ P
                        · have a4194271 := add_yes a1048573 h4194271
                          exact leaf_33 h a4194271 b155383
                        · have b4194271 := add_ban b155383 h4194271
                          by_cases h8662657 : 8662657 ∈ P
                          · have a8662657 := add_yes a1048573 h8662657
                            exact leaf_34 h a8662657 b4194271
                          · have b8662657 := add_ban b4194271 h8662657
                            by_cases h16248703 : q8a ∈ P
                            · have a16248703 := add_yes a1048573 h16248703
                              exact leaf_35 h a16248703 b8662657
                            · have b16248703 := add_ban b8662657 h16248703
                              exact leaf_36 h a1048573 b16248703
                      · have b1048573 := add_ban b155383 h1048573
                        exact leaf_37 h a524287 b1048573
                    · have b524287 := add_ban b155383 h524287
                      exact leaf_38 h a524221 b524287
                  · have b524221 := add_ban b155383 h524221
                    exact leaf_39 h a262111 b524221
                · have b262111 := add_ban b155383 h262111
                  exact leaf_40 h a131071 b262111
            · have b131071 := add_ban b16381 h131071
              by_cases h155383 : 155383 ∈ P
              · have a155383 := add_yes a126943 h155383
                by_cases h262111 : 262111 ∈ P
                · have a262111 := add_yes a155383 h262111
                  exact leaf_41 h a262111 b131071
                · have b262111 := add_ban b131071 h262111
                  exact leaf_42 h a155383 b262111
              · have b155383 := add_ban b131071 h155383
                exact leaf_43 h a126943 b155383
          · have b126943 := add_ban b16381 h126943
            by_cases h131071 : 131071 ∈ P
            · have a131071 := add_yes a19423 h131071
              by_cases h155383 : 155383 ∈ P
              · have a155383 := add_yes a131071 h155383
                by_cases h262111 : 262111 ∈ P
                · have a262111 := add_yes a155383 h262111
                  by_cases h524221 : 524221 ∈ P
                  · have a524221 := add_yes a262111 h524221
                    by_cases h524287 : 524287 ∈ P
                    · have a524287 := add_yes a524221 h524287
                      by_cases h1048573 : 1048573 ∈ P
                      · have a1048573 := add_yes a524287 h1048573
                        by_cases h1769281 : 1769281 ∈ P
                        · have a1769281 := add_yes a1048573 h1769281
                          exact leaf_44 h a1769281 b126943
                        · have b1769281 := add_ban b126943 h1769281
                          exact leaf_45 h a1048573 b1769281
                      · have b1048573 := add_ban b126943 h1048573
                        exact leaf_46 h a524287 b1048573
                    · have b524287 := add_ban b126943 h524287
                      exact leaf_47 h a524221 b524287
                  · have b524221 := add_ban b126943 h524221
                    exact leaf_48 h a262111 b524221
                · have b262111 := add_ban b126943 h262111
                  exact leaf_49 h a155383 b262111
              · have b155383 := add_ban b126943 h155383
                exact leaf_50 h a131071 b155383
            · have b131071 := add_ban b126943 h131071
              exact leaf_51 h a19423 b131071
        · have b19423 := add_ban b16381 h19423
          exact leaf_52 h a8191 b19423
    · have b8191 := add_ban b7933 h8191
      exact leaf_53 h a0 b8191

end Erdos1052Eight

/- Transfer the common sieve and repeated-prime budget to the sparse forest. -/

namespace Erdos1052Eight
open Erdos1052Cutoff
open Erdos1052ThinSingle (weight)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

private theorem sum_le_product (S : Finset ℕ) (f : ℕ → ℚ) (pos : ∀ r ∈ S, 0 ≤ f r) :
    1 + ∑ r ∈ S, f r ≤ ∏ r ∈ S, (1 + f r) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert r S hr ih =>
    have rem := ih (fun q hq ↦ pos q (Finset.mem_insert_of_mem hq))
    have p := pos r (Finset.mem_insert_self r S)
    have sum : 0 ≤ ∑ q ∈ S,f q := Finset.sum_nonneg fun q hq ↦ pos q (Finset.mem_insert_of_mem hq)
    rw [Finset.sum_insert hr,Finset.prod_insert hr]
    nlinarith [mul_nonneg p sum,mul_nonneg p (sub_nonneg.mpr rem)]

theorem count_charge {S : Finset ℕ} (adm : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (cap : ∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097) :
    ((S.card:ℚ)+3)*weight S ≤ 4/2097 := by
  let s : ℚ := S.card
  have s0 : 0 ≤ s := Nat.cast_nonneg _
  have rp (r) (hr : r ∈ S) : (1:ℚ) < r := by
    exact_mod_cast (show 1<r by have := (adm r hr).1; omega)
  let f := fun r : ℕ ↦ (s+3)/((r:ℚ)-1)
  have f0 (r) (hr : r ∈ S) : 0 ≤ f r := div_nonneg (by linarith) (by linarith [rp r hr])
  have factor (r) (hr : r ∈ S) : 1+f r ≤ ((r:ℚ)+1)/(r-2-s) := by
    have ad : s+3 ≤ (r:ℚ) := by dsimp [s]; exact_mod_cast (adm r hr).2
    have den : 0 < (r:ℚ)-2-s := by linarith
    have eq : ((r:ℚ)+1)/(r-2-s) = 1 + (s+3)/(r-2-s) := by field_simp; ring
    rw [eq]
    exact add_le_add_right (div_le_div_of_nonneg_left (by linarith) den (by linarith)) _
  have prod := (sum_le_product S f f0).trans ((Finset.prod_le_prod (fun r hr ↦ by linarith [f0 r hr]) factor).trans cap)
  have tot : ∑ r ∈ S,f r = (s+3)*weight S := by
    unfold weight
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    dsimp [f]
    ring
  rw [tot] at prod
  change (s+3)*weight S ≤ _
  linarith

private theorem distant_of_tiny {S : Finset ℕ} (floor : ∀ r ∈ S, 128 ≤ r) (tiny : weight S ≤ 1/(threshold:ℚ))
    (r : ℕ) (hr : r ∈ S) : 25000 ≤ r := by
  have pos (q) (hq : q ∈ S) : (1:ℚ) < q := by exact_mod_cast (show 1<q by have := floor q hq; omega)
  have nn (q) (hq : q ∈ S) : 0 ≤ 1/((q:ℚ)-1) := div_nonneg (by norm_num) (by linarith [pos q hq])
  have h1 := (Finset.single_le_sum nn hr).trans tiny
  have le := (div_le_div_iff₀ (show 0 < (r:ℚ)-1 by linarith [pos r hr]) (by decide +kernel : (0:ℚ)<threshold)).mp h1
  norm_num [threshold] at le
  exact_mod_cast (show (25000:ℚ) ≤ r by linarith)

set_option maxHeartbeats 1000000 in
theorem to_family {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n)
    (a : 48 ≤ padicValNat 2 n) (floor : ∀ r ∈ S, 128 ≤ r)
    (known : ∀ q ∈ anchors, q ∣ n)
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q < 5057 → q = 2 ∨ q ∈ anchors)
    (tiny : weight S ≤ 1/(threshold:ℚ)) : Family n S := by
  have large := distant_of_tiny floor tiny
  have always (q) (hq : q ∈ anchors) : q ∈ simple n S := by
    have qa : q.Prime ∧ q ≠ 2 ∧ q < 25000 := by
      simp only [anchors,List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
    exact (mem_simple h.2.ne').mpr ⟨qa.1,qa.2.1,known q hq,fun mem ↦ (not_le_of_gt qa.2.2) (large q mem)⟩
  have two : 2 ∣ n := dvd_of_one_le_padicValNat ((by decide : 1 ≤ 48).trans a)
  obtain ⟨K,K',P,hP,hK,_,_,E,pm⟩ := setup7 h hs two
  have same : P = simple n S := Finset.ext fun q ↦ (pm q).trans (mem_simple h.2.ne').symm
  subst P
  obtain ⟨_,_,unique,_⟩ := facts hP hK E
  refine ⟨h,hs,a,large,always,?_,?_⟩
  · intro q hq lt
    obtain ⟨pr,ne,dv,_⟩ := (mem_simple h.2.ne').mp hq
    exact (small q pr dv lt).resolve_left ne
  · intro q hq lo
    have no3 : ¬3 ∣ q+1 := by
      intro dv
      have nq : 3 ∉ S := fun mem ↦ by have := floor 3 mem; omega
      have eq := unique 3 (by decide) (by decide) nq q hq 5 (always 5 (by decide)) dv (by decide)
      omega
    have no3q : ¬3 ∣ q := by
      intro dv
      have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) (hP q hq).1).mp dv
      omega
    omega

end Erdos1052Eight

namespace Erdos1052Eight
open Erdos1052ThinSingle (weight)

theorem cardinality_bound {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n)
    (adm : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (cap : ∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097)
    (a : 48 ≤ padicValNat 2 n) (core : ∀ q ∈ anchors, q ∣ n)
    (low : ∀ q : ℕ, q.Prime → q ∣ n → q < 5057 → q = 2 ∨ q ∈ anchors) :
    S.card ≤ 7629947541 := by
  have wm : 1/(threshold:ℚ) < weight S := by
    by_contra! tiny
    exact no_sparse (sparse_of_tiny (to_family h hs a (fun z hz ↦ (adm z hz).1) core low tiny) tiny)
  have lower := mul_lt_mul_of_pos_left wm (by positivity : (0:ℚ)<S.card+3)
  have upper := count_charge adm cap
  norm_num [threshold] at lower
  have small : (S.card:ℚ) < 7629947542 := by linarith only [lower,upper]
  have count : S.card < 7629947542 := by exact_mod_cast small
  omega

end Erdos1052Eight


theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R3.H2 := by
  refine ⟨7629947541,?_⟩
  intro n h _ S hs adm cap _ h3 h5 h7 h19 _ _ _ h31 small h223 h607 h3967 a _
  have core (q) (hq : q ∈ Erdos1052Eight.anchors) : q ∣ n := by
    simp only [Erdos1052Eight.anchors,List.mem_cons,List.mem_nil_iff,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  have bound := Erdos1052Eight.cardinality_bound h hs adm cap a core (fun q pr dv below ↦ by
    simpa only [Erdos1052Eight.anchors,List.mem_cons,List.mem_nil_iff,or_false] using small q pr dv below)
  exact (Finset.card_le_card (Finset.filter_subset _ S)).trans bound
