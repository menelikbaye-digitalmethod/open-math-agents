import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1

/-!
The support gap of @Dolcruz (#50168) for arbitrary primes reduces to a finite
48-bit gap among primes up to 2^64 and a finite bound on unused prime labels.
At a cutoff m, each remaining non-Mersenne chain consumes an unused label or one
of the four ternary valuations. Distinct Mersenne endpoints grow geometrically.
This gives the explicit completion factor ((m+1)/(m-1))^c * (m+1)/(m-3).
The original exact search was given in desk notes #238343–238345.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1
open Finset
open scoped Classical

/-- A fixed finite support gap with 48 binary digits of separation. -/
def H1 : Prop := ∀ X : Finset ℕ, (∀ p∈X, p.Prime ∧ 3<p ∧ p≤2^64) →
  (∑ p∈X,(p+1).factorization 3) ≤ 4 →
  (∀ r, 3<r → (∑ p∈X,(p+1).factorization r) ≤ if r∈X then 1 else 0) →
  31∉X → 61∉X → (128:ℚ)*(∏ p∈X,((p:ℚ)+1)/p) < 243 →
  (2^48+1:ℚ)*128*(∏ p∈X,((p:ℚ)+1)/p) < 2^48*243

/-- Count the unused ordinary prime labels among the finite prefix. -/
def H2 : Prop := ∀ X : Finset ℕ, (∀ p∈X,p.Prime ∧ 3<p ∧ p≤2^64) →
  (∑ p∈X,(p+1).factorization 3) ≤ 4 →
  (∀ r, 3<r → (∑ p∈X,(p+1).factorization r) ≤ if r∈X then 1 else 0) →
  (X.filter (fun r => ∀ p∈X, ¬r∣p+1)).card ≤ 70

theorem tail_bound (T : Finset ℕ) (hp : ∀ p ∈ T, p.Prime ∧ 3 < p)
    (uniq : ∀ r ∈ T, ∀ p ∈ T, ∀ q ∈ T, r ∣ p+1 → r ∣ q+1 → p=q) :
    (∏ p ∈ T, ((p:ℚ)+1)/p) ≤
      ∏ p ∈ T.filter (fun p => ∀ r ∈ T, ¬ r ∣ p+1), ((p:ℚ)+1)/(p-1) := by
  classical
  let L := T.filter (fun p => ∀ r ∈ T, ¬ r ∣ p+1)
  let U := T \ L
  let C (p : ℕ) := ((p:ℚ)+1)/(p-1)
  let A (p : ℕ) := (p:ℚ)/(p-1)
  have hLT : L ⊆ T := filter_subset _ _
  have hUT : U ⊆ T := sdiff_subset
  have choice (p : ℕ) : ∃ r, p ∈ U → r ∈ T ∧ r ∣ p+1 := by
    by_cases h : p ∈ U
    · obtain ⟨ht,hl⟩ := mem_sdiff.mp h
      have hn : ¬ ∀ r ∈ T, ¬r ∣ p+1 := fun H => hl (mem_filter.mpr ⟨ht,H⟩)
      push Not at hn
      obtain ⟨r,hr,hd⟩ := hn
      exact ⟨r,fun _ => ⟨hr,hd⟩⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose f hf using choice
  have inj : Set.InjOn f (U : Set ℕ) := by
    intro p hpu q hqu he
    exact uniq (f p) (hf p hpu).1 p (hUT hpu) q (hUT hqu) (hf p hpu).2
      (he ▸ (hf q hqu).2)
  have himg : U.image f ⊆ T := by
    intro r hr
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
    exact (hf p hp).1
  have hpos (p) (ht : p ∈ T) : (3:ℚ) < p := by exact_mod_cast (hp p ht).2
  have apos (p) (ht : p ∈ T) : 0 < A p :=
    div_pos (by linarith [hpos p ht]) (by linarith [hpos p ht])
  have cpos (p) (ht : p ∈ T) : 0 < C p :=
    div_pos (by linarith [hpos p ht]) (by linarith [hpos p ht])
  have edge (p) (hu : p ∈ U) : C p ≤ A (f p) := by
    obtain ⟨hr,hd⟩ := hf p hu
    obtain ⟨hprime,hn⟩ := hp p (hUT hu)
    obtain ⟨rprime,rn⟩ := hp _ hr
    have op := hprime.odd_of_ne_two (by omega)
    have or' := rprime.odd_of_ne_two (by omega)
    have evenp : 2 ∣ p+1 := by obtain ⟨k,hk⟩ := op; omega
    have div := Nat.Coprime.mul_dvd_of_dvd_of_dvd or'.coprime_two_left evenp hd
    have hs : (2:ℚ)*(f p) ≤ p+1 := by exact_mod_cast Nat.le_of_dvd (by omega : 0 < p+1) div
    apply (div_le_div_iff₀ (by linarith [hpos p (hUT hu)]) (by linarith [hpos _ hr])).mpr
    nlinarith
  have hcharge : (∏ p ∈ U, C p) ≤ ∏ p ∈ T, A p := calc
    _ ≤ ∏ p ∈ U, A (f p) := prod_le_prod (fun p hu => (cpos p (hUT hu)).le) edge
    _ = ∏ r ∈ U.image f, A r := (prod_image inj).symm
    _ ≤ _ := prod_le_prod_of_subset_of_one_le himg (fun r hr => (apos r (himg hr)).le)
      (fun r hr _ => (le_div_iff₀ (by linarith [hpos r hr])).mpr (by linarith))
  have hmass : (∏ p ∈ T, ((p:ℚ)+1)/p) * (∏ p ∈ T, A p) = ∏ p ∈ T, C p := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro p ht
    dsimp [A,C]
    field_simp [show (p:ℚ)≠0 by linarith [hpos p ht], show (p:ℚ)-1≠0 by linarith [hpos p ht]]
  apply (le_of_mul_le_mul_right _ (prod_pos apos))
  change _ ≤ (∏ p ∈ L, C p) * ∏ p ∈ T, A p
  rw [hmass, ← prod_sdiff (f:=C) hLT, mul_comm (∏ _ ∈ T\L, _)]
  exact mul_le_mul_of_nonneg_left hcharge (prod_nonneg fun p hl => (cpos p (hLT hl)).le)

theorem ledger_unique {P : Finset ℕ} (hpr : ∀ p∈P, p.Prime ∧ 3<p)
    (hv : ∀ r, 3<r → (∑ p∈P, (p+1).factorization r) ≤ if r ∈ P then 1 else 0) :
    ∀ r∈P, ∀ p∈P, ∀ q∈P, r∣p+1 → r∣q+1 → p=q := by
  classical
  intro r hr p hp q hq hd he
  by_contra hne
  have hw := hv r (hpr r hr).2
  rw [if_pos hr] at hw
  have hw₁ := (hpr r hr).1.factorization_pos_of_dvd (by omega : p+1 ≠ 0) hd
  have hw₂ := (hpr r hr).1.factorization_pos_of_dvd (by omega : q+1 ≠ 0) he
  have sub : ({p,q} : Finset ℕ) ⊆ P := Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hq)
  have sum := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun t : ℕ => (t+1).factorization r)
    sub (fun _ _ _ => Nat.zero_le _)
  simp [hne] at sum
  omega

theorem ledger_tail {P T : Finset ℕ} (hTP : T ⊆ P) (hpr : ∀ p∈P, p.Prime ∧ 3<p)
    (hv : ∀ r, 3<r → (∑ p∈P, (p+1).factorization r) ≤ if r ∈ P then 1 else 0) :
    (∏ p ∈ T, ((p:ℚ)+1)/p) ≤
      ∏ p ∈ T.filter (fun p => ∀ r ∈ T, ¬ r ∣ p+1), ((p:ℚ)+1)/(p-1) :=
  tail_bound T (fun p hp => hpr p (hTP hp)) (fun r hr p hp q hq =>
    ledger_unique hpr hv r (hTP hr) p (hTP hp) q (hTP hq))

theorem mersenne_tail (M : Finset ℕ) (m : ℕ) (hm : 5 ≤ m)
    (hlo : ∀ p ∈ M, m ≤ p) (hpow : ∀ p ∈ M, ∃ i : ℕ, p+1=2^i) :
    (∏ p ∈ M, ((p:ℚ)+1)/(p-1)) ≤ ((m:ℚ)+1)/(m-3) := by
  induction M using Finset.induction_on_min generalizing m with
  | empty =>
    simp only [prod_empty]
    have h : (5:ℚ) ≤ m := by exact_mod_cast hm
    exact (le_div_iff₀ (by linarith)).mpr (by linarith)
  | insert p M hmin ih =>
    have hp : p ∉ M := fun h => (lt_irrefl p) (hmin p h)
    have hmp := hlo p (mem_insert_self ..)
    obtain ⟨i,hi⟩ := hpow p (mem_insert_self ..)
    have gap (q : ℕ) (hq : q∈M) : 2*p+1 ≤ q := by
      obtain ⟨j,hj⟩ := hpow q (mem_insert_of_mem hq)
      have hlt := hmin q hq
      have exp : i < j := by
        by_contra! h
        have := Nat.pow_le_pow_right (by decide : 0<2) h
        omega
      have hle := Nat.pow_le_pow_right (by decide : 0<2) (show i+1≤j by omega)
      rw [pow_succ] at hle
      omega
    have htail := ih (2*p+1) (by omega) gap (fun q hq => hpow q (mem_insert_of_mem hq))
    rw [prod_insert hp]
    have m5 : (5:ℚ) ≤ m := by exact_mod_cast hm
    have p5 : (m:ℚ) ≤ p := by exact_mod_cast hmp
    have hfrac : 0 ≤ ((p:ℚ)+1)/(p-1) := div_nonneg (by linarith) (by linarith)
    apply (mul_le_mul_of_nonneg_left htail hfrac).trans
    push_cast
    calc
      _ ≤ ((p:ℚ)+1)/(p-3) := by
        rw [div_mul_div_comm]
        apply (div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)).mpr
        nlinarith
      _ ≤ _ := by
        apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
        nlinarith

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1.H1 := by
  classical
  intro finiteGap freeBound
  let cost (p r : ℕ) := (p+1).factorization r
  let free (X : Finset ℕ) := X.filter fun r => ∀ p ∈ X, ¬ r ∣ p+1
  let leaves (T : Finset ℕ) := T.filter fun p => ∀ r ∈ T, ¬ r ∣ p+1
  let pure (p : ℕ) : Prop := ∃ i : ℕ, p+1=2^i
  have label_facts {P : Finset ℕ} (h : ∀ r, 3<r →
      (∑ p∈P,cost p r) ≤ if r∈P then 1 else 0) {r : ℕ} (hr : r.Prime) (hr3 : 3<r) :
      (∀ p∈P, r∣p+1 → r∈P) ∧ (∀ p∈P, ∀ q∈P, r∣p+1 → r∣q+1 → p=q) := by
    have hb := h r hr3
    have cap : (∑ p∈P,cost p r) ≤ 1 := hb.trans (by split_ifs <;> decide)
    have pos {p : ℕ} (hd : r∣p+1) : 0<cost p r :=
      hr.factorization_pos_of_dvd (by omega) hd
    constructor
    · intro p hp hd
      by_contra hn
      rw [if_neg hn] at hb
      have low := single_le_sum (f:=fun t : ℕ => cost t r) (fun _ _ => Nat.zero_le _) hp
      have := pos hd
      omega
    · intro p hp q hq hdp hdq
      by_contra ne
      have sub : ({p,q} : Finset ℕ) ⊆ P := by
        intro x hx
        simp only [mem_insert,mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have c := sum_le_sum_of_subset_of_nonneg (f:=fun t => cost t r) sub (fun _ _ _ => Nat.zero_le _)
      rw [sum_pair ne] at c
      have a := pos hdp
      have b := pos hdq
      omega
  have resource_bound {P X : Finset ℕ} (hX : X⊆P)
      (budget : (∑ p∈P,cost p 3) ≤ 4)
      (labels : ∀ r, 3<r → (∑ p∈P,cost p r) ≤ if r∈P then 1 else 0) :
      ((leaves (P \ X)).filter fun p => ¬pure p).card + (∑ p∈X,cost p 3)
        ≤ (free X).card + 4 := by
    classical
    let T := P \ X
    let L := (leaves T).filter fun p => ¬pure p
    let D := L.filter fun p => 3∣p+1
    let O := L.filter fun p => ¬3∣p+1
    have hTL {p : ℕ} (hp : p∈L) : p∈T := (mem_filter.mp (mem_filter.mp hp).1).1
    have hOP {p : ℕ} (hp : p∈O) : p∈P := (mem_sdiff.mp (hTL (mem_filter.mp hp).1)).1
    have unused (p : ℕ) (hp : p∈O) : ∃ r∈free X, r.Prime ∧ 3<r ∧ r∣p+1 := by
      obtain ⟨hL,h3⟩ := mem_filter.mp hp
      obtain ⟨hleaf,hn⟩ := mem_filter.mp hL
      obtain ⟨hT,nt⟩ := mem_filter.mp hleaf
      rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p+1) with yes | ⟨r,rp,rd,ro⟩
      · exact (hn yes).elim
      have r2 : r≠2 := by rintro rfl; exact absurd ro (by decide)
      have r3 : r≠3 := by rintro rfl; exact h3 rd
      have large : 3<r := by have := rp.two_le; omega
      obtain ⟨inside,uniq⟩ := label_facts labels rp large
      have rP := inside p (hOP hp) rd
      have rX : r∈X := by
        by_contra hn
        exact nt r (mem_sdiff.mpr ⟨rP,hn⟩) rd
      refine ⟨r,mem_filter.mpr ⟨rX,?_⟩,rp,large,rd⟩
      intro q hq qd
      exact (mem_sdiff.mp hT).2 (uniq q (hX hq) p (hOP hp) qd rd ▸ hq)
    let f (p : ℕ) := if hp : p∈O then (unused p hp).choose else 0
    have spec (p : ℕ) (hp : p∈O) : f p∈free X ∧ (f p).Prime ∧ 3<f p ∧ f p∣p+1 := by
      simpa only [f,dif_pos hp] using (unused p hp).choose_spec
    have hO : O.card ≤ (free X).card := by
      apply Finset.card_le_card_of_injOn f (fun p hp => (spec p hp).1)
      intro p hp q hq eq
      obtain ⟨_,pr,gt,dv⟩ := spec p hp
      exact (label_facts labels pr gt).2 p (hOP hp) q (hOP hq) dv (eq ▸ (spec q hq).2.2.2)
    have hD : D.card ≤ ∑ p∈D,cost p 3 := by
      calc
        D.card = ∑ _p∈D, 1 := by simp
        _ ≤ _ := sum_le_sum fun p hp => Nat.prime_three.factorization_pos_of_dvd (by omega) (mem_filter.mp hp).2
    have dis : Disjoint D X := disjoint_left.mpr fun p hp => (mem_sdiff.mp (hTL (mem_filter.mp hp).1)).2
    have sub : D ∪ X ⊆ P := union_subset (fun _ hp => (mem_sdiff.mp (hTL (mem_filter.mp hp).1)).1) hX
    have hs := (sum_le_sum_of_subset_of_nonneg (f:=fun p => cost p 3) sub (fun _ _ _ => Nat.zero_le _)).trans budget
    rw [sum_union dis] at hs
    have hc : D.card + O.card = L.card := card_filter_add_card_filter_not ..
    change L.card + _ ≤ _
    omega
  let abundance (X : Finset ℕ) : ℚ := ∏ p∈X, ((p:ℚ)+1)/p
  let ternary (X : Finset ℕ) := ∑ p∈X,cost p 3
  let tailCap (m c : ℕ) : ℚ := (((m:ℚ)+1)/(m-1))^c * (((m:ℚ)+1)/(m-3))
  have coarse_tail {P X : Finset ℕ} (hX : X⊆P) (hp : ∀ p∈P, p.Prime ∧ 3<p)
      (budget : ternary P ≤ 4)
      (labels : ∀ r, 3<r → (∑ p∈P,cost p r) ≤ if r∈P then 1 else 0)
      {m : ℕ} (hm : 5 ≤ m) (hlo : ∀ p ∈ P \ X, m ≤ p) :
      abundance (P\X) ≤ tailCap m ((free X).card + (4-ternary X)) := by
    classical
    let T := P\X
    let L := leaves T
    let M := L.filter pure
    let D := L.filter fun p => ¬pure p
    let C := fun p : ℕ => ((p:ℚ)+1)/(p-1)
    have hLT : L ⊆ T := filter_subset _ _
    have hTL : T ⊆ P := sdiff_subset
    have hpath : abundance T ≤ ∏ p∈L,C p := ledger_tail hTL hp labels
    have hM := mersenne_tail M m hm (fun p hp => hlo p (hLT (mem_filter.mp hp).1))
      (fun _ hp => (mem_filter.mp hp).2)
    have m5 : (5:ℚ) ≤ m := by exact_mod_cast hm
    have hle {p : ℕ} (hp : p∈L) : C p ≤ C m := by
      have hmp : (m:ℚ) ≤ p := by exact_mod_cast hlo p (hLT hp)
      dsimp [C]
      apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
      nlinarith
    have cp {p : ℕ} (hp : p∈L) : 0 ≤ C p := by
      have hmp : (m:ℚ) ≤ p := by exact_mod_cast hlo p (hLT hp)
      exact div_nonneg (by linarith) (by linarith)
    have one : 1 ≤ C m := by dsimp [C]; apply (le_div_iff₀ (by linarith)).mpr; linarith
    have count := resource_bound hX budget labels
    change D.card + ternary X ≤ (free X).card + 4 at count
    have bx := (sum_le_sum_of_subset_of_nonneg (f:=fun p => cost p 3) hX
      (fun _ _ _ => Nat.zero_le _)).trans budget
    change ternary X ≤ 4 at bx
    have hD : (∏ p∈D,C p) ≤ (C m)^((free X).card + (4-ternary X)) := calc
      _ ≤ ∏ _p∈D, C m := prod_le_prod (fun p hp => cp (mem_filter.mp hp).1)
        (fun p hp => hle (mem_filter.mp hp).1)
      _ = (C m)^D.card := by simp
      _ ≤ _ := pow_le_pow_right₀ one (by omega)
    have split : (∏ p∈M,C p)*(∏ p∈D,C p) = ∏ p∈L,C p := prod_filter_mul_prod_filter_not _ _ _
    rw [← split] at hpath
    calc
      _ ≤ _ := hpath
      _ = (∏ p∈D,C p)*(∏ p∈M,C p) := mul_comm _ _
      _ ≤ _ := mul_le_mul hD hM (prod_nonneg fun p hp => cp (mem_filter.mp hp).1)
        (pow_nonneg (by linarith : 0 ≤ C m) _)
  let D : ℕ := 2^128
  let strictGap (s t : ℕ) (T : Finset ℕ) : Prop :=
    ((D+1 : ℕ):ℚ) * s * abundance T < (D:ℚ) * t
  have abundance_ge_one {T : Finset ℕ} (hp : ∀ p∈T,0<p) : 1 ≤ abundance T := by
    apply Finset.one_le_prod
    intro p h
    have h' : (0:ℚ) < p := by exact_mod_cast hp p h
    exact (le_div_iff₀ h').mpr (by linarith)
  have original_gap {P : Finset ℕ} (hp : ∀ p∈P,p.Prime ∧ 3<p)
      (pass : (128:ℚ)*abundance P < 243 → strictGap 128 243 P) :
      let S := 128*∏ p∈P,(p+1)
      let K := 243*∏ p∈P,p
      S<K → (2^128+1)*S < 2^128*K := by
    intro S K less
    have pos : 0 < ∏ p∈P,(p:ℚ) := prod_pos fun p h => by exact_mod_cast (hp p h).1.pos
    have aeq : abundance P = (∏ p∈P,((p:ℚ)+1))/(∏ p∈P,(p:ℚ)) := by
      dsimp only [abundance]
      rw [prod_div_distrib]
    have ss : (S:ℚ) = 128*∏ p∈P,((p:ℚ)+1) := by simp [S]
    have kk : (K:ℚ) = 243*∏ p∈P,(p:ℚ) := by simp [K]
    have lessR : (S:ℚ)<K := by exact_mod_cast less
    rw [ss,kk] at lessR
    have gap := pass (by rwa [aeq,← mul_div_assoc,div_lt_iff₀ pos])
    dsimp only [strictGap] at gap
    rw [aeq,← mul_div_assoc,div_lt_iff₀ pos] at gap
    have goalR : (((D+1:ℕ):ℚ))*S < (D:ℚ)*K := by
      rw [ss,kk]
      simpa only [mul_assoc, Nat.cast_ofNat] using gap
    exact_mod_cast goalR
  have prefix_ledger {P : Finset ℕ} (hp : ∀ p∈P,p.Prime ∧ 3<p) (M : ℕ)
      (labels : ∀ r, 3<r → (∑ p∈P,cost p r) ≤ if r∈P then 1 else 0) :
      let X := P.filter (· ≤ M)
      ∀ r, 3<r → (∑ p∈X,cost p r) ≤ if r∈X then 1 else 0 := by
    classical
    intro X r gt
    have sub : X⊆P := filter_subset _ _
    by_cases mem : r∈X
    · rw [if_pos mem]
      have hh := labels r gt
      rw [if_pos (sub mem)] at hh
      exact (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)).trans hh
    · rw [if_neg mem]
      apply le_of_eq (sum_eq_zero ?_)
      intro p hpm
      by_cases pr : r.Prime
      · apply Nat.factorization_eq_zero_of_not_dvd
        intro dvd
        have rp := (label_facts labels pr gt).1 p (sub hpm) dvd
        have bound := Nat.le_of_dvd (by omega : 0<p+1) dvd
        have ro := pr.odd_of_ne_two (by omega)
        have po := (hp p (sub hpm)).1.odd_of_ne_two (by have := (hp p (sub hpm)).2; omega)
        have rle : r≤p := by have := Nat.odd_iff.mp ro; have := Nat.odd_iff.mp po; omega
        exact mem (mem_filter.mpr ⟨rp,rle.trans (mem_filter.mp hpm).2⟩)
      · exact Nat.factorization_eq_zero_of_not_prime _ pr
  have finite_cutoff
      (finiteGap : ∀ X : Finset ℕ, (∀ p∈X, p.Prime ∧ 3<p ∧ p≤2^64) →
        (∑ p∈X,cost p 3) ≤ 4 →
        (∀ r, 3<r → (∑ p∈X,cost p r) ≤ if r∈X then 1 else 0) →
        31∉X → 61∉X → (128:ℚ)*abundance X < 243 →
        (2^48+1:ℚ)*128*abundance X < 2^48*243)
      (freeBound : ∀ X : Finset ℕ, (∀ p∈X,p.Prime ∧ 3<p ∧ p≤2^64) →
        (∑ p∈X,cost p 3) ≤ 4 →
        (∀ r, 3<r → (∑ p∈X,cost p r) ≤ if r∈X then 1 else 0) → (free X).card ≤ 70) :
      ∀ P : Finset ℕ,
      ((∀ p ∈ P, p.Prime ∧ 3<p) ∧ (∑ p ∈ P,(p+1).factorization 3) ≤ 4 ∧
        ∀ r, 3<r → (∑ p ∈ P,(p+1).factorization r) ≤ if r∈P then 1 else 0) →
      31∉P → 61∉P →
      let S := 128*∏ p∈P,(p+1)
      let K := 243*∏ p∈P,p
      S<K → (2^128+1)*S < 2^128*K := by
    classical
    intro P h n31 n61
    obtain ⟨hp,budget,ledger⟩ := h
    apply original_gap hp
    intro sub
    let X := P.filter (· ≤ 2^64)
    let T := P\X
    have hX : X ⊆ P := filter_subset _ _
    have hT : T ⊆ P := sdiff_subset
    have hpX (p : ℕ) (pm : p∈X) : p.Prime ∧ 3<p ∧ p≤2^64 :=
      ⟨(hp p (hX pm)).1,(hp p (hX pm)).2,(mem_filter.mp pm).2⟩
    have bX : (∑ p∈X,cost p 3) ≤ 4 :=
      (sum_le_sum_of_subset_of_nonneg hX (fun _ _ _ => Nat.zero_le _)).trans budget
    have lX := prefix_ledger hp (2^64) ledger
    have fX := freeBound X hpX bX lX
    have split : abundance P = abundance X*abundance T := by
      dsimp only [abundance,T]
      rw [←prod_sdiff hX,mul_comm]
    have nonneg := abundance_ge_one (T:=X) (fun p pm => (hp p (hX pm)).1.pos)
    have hge := abundance_ge_one (T:=T) (fun p pm => (hp p (hT pm)).1.pos)
    have hmul : 128*abundance X ≤ 128*abundance P := by
      rw [split,mul_comm (abundance X),← mul_assoc]
      gcongr
      linarith
    have good := finiteGap X hpX bX lX (fun h => n31 (hX h)) (fun h => n61 (hX h)) (hmul.trans_lt sub)
    have mt (p : ℕ) (pm : p∈T) : 2^64+1 ≤ p := by
      obtain ⟨inP,abs⟩ := mem_sdiff.mp pm
      exact Nat.lt_of_not_ge (fun h => abs (mem_filter.mpr ⟨inP,h⟩))
    have co := coarse_tail hX hp budget ledger (by decide : 5 ≤ 2^64+1) mt
    let m : ℕ := 2^64+1
    let k := (free X).card + (4-ternary X)
    have kc : k ≤ 74 := by unfold k; omega
    have base : (1:ℚ) ≤ ((m:ℚ)+1)/(m-1) := by norm_num [m]
    have tailMono : tailCap m k ≤ tailCap m 74 := by
      dsimp only [tailCap]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ base kc) (by norm_num [m])
    have tailGood : abundance T ≤ tailCap m 74 := co.trans tailMono
    have numeric : ((D+1:ℕ):ℚ) * 2^48 * tailCap m 74 < (D:ℚ)*(2^48+1) := by
      norm_num [D,tailCap,m]
    have final : ((D+1:ℕ):ℚ)*128*abundance P < (D:ℚ)*243 := by
      rw [split]
      have Xpos : 0 < abundance X := by linarith
      have small := mul_lt_mul_of_pos_right numeric (show 0 < (128:ℚ)*abundance X by positivity)
      have mid := mul_le_mul_of_nonneg_left tailGood (show 0 ≤ ((D+1:ℕ):ℚ)*2^48*(128*abundance X) by positivity)
      have last := mul_lt_mul_of_pos_left good (show (0:ℚ)<D by norm_num [D])
      nlinarith only [small,mid,last]
    exact final
  exact finite_cutoff finiteGap freeBound

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H1_R1
