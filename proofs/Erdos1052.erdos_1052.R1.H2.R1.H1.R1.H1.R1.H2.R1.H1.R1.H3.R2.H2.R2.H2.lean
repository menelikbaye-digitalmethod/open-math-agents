import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R2_H2_R2
import Mathlib

namespace OMA.SupportGap
open Finset
open scoped Classical

def cost (p r : ℕ) := (p+1).factorization r
def free (X : Finset ℕ) := X.filter fun r => ∀ p ∈ X, ¬ r ∣ p+1
def leaves (T : Finset ℕ) := T.filter fun p => ∀ r ∈ T, ¬ r ∣ p+1
def pure (p : ℕ) : Prop := ∃ i : ℕ, p+1=2^i

theorem label_facts {P : Finset ℕ} (h : ∀ r, 3<r →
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

theorem resource_bound {P X : Finset ℕ} (hX : X⊆P)
    (budget : (∑ p∈P,cost p 3) ≤ 6)
    (labels : ∀ r, 3<r → (∑ p∈P,cost p r) ≤ if r∈P then 1 else 0) :
    ((leaves (P \ X)).filter fun p => ¬pure p).card + (∑ p∈X,cost p 3)
      ≤ (free X).card + 6 := by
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

def abundance (X : Finset ℕ) : ℚ := ∏ p∈X, ((p:ℚ)+1)/p
def ternary (X : Finset ℕ) := ∑ p∈X,cost p 3
def tailCap (m c : ℕ) : ℚ := (((m:ℚ)+1)/(m-1))^c * (((m:ℚ)+1)/(m-3))

theorem coarse_tail {P X : Finset ℕ} (hX : X⊆P) (hp : ∀ p∈P, p.Prime ∧ 3<p)
    (budget : ternary P ≤ 6)
    (labels : ∀ r, 3<r → (∑ p∈P,cost p r) ≤ if r∈P then 1 else 0)
    {m : ℕ} (hm : 5 ≤ m) (hlo : ∀ p ∈ P \ X, m ≤ p) :
    abundance (P\X) ≤ tailCap m ((free X).card + (6-ternary X)) := by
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
  change D.card + ternary X ≤ (free X).card + 6 at count
  have bx := (sum_le_sum_of_subset_of_nonneg (f:=fun p => cost p 3) hX
    (fun _ _ _ => Nat.zero_le _)).trans budget
  change ternary X ≤ 6 at bx
  have hD : (∏ p∈D,C p) ≤ (C m)^((free X).card + (6-ternary X)) := calc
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

def D : ℕ := 2^30

def strictGap (s t : ℕ) (T : Finset ℕ) : Prop :=
  ((D+1 : ℕ):ℚ) * s * abundance T < (D:ℚ) * t

theorem abundance_split {p : ℕ} {T : Finset ℕ} (hp : p∈T) :
    abundance T = (((p:ℚ)+1)/p) * abundance (T.erase p) := by
  exact (Finset.mul_prod_erase _ _ hp).symm

theorem abundance_ge_one {T : Finset ℕ} (hp : ∀ p∈T,0<p) : 1 ≤ abundance T := by
  apply Finset.one_le_prod
  intro p h
  have h' : (0:ℚ) < p := by exact_mod_cast hp p h
  exact (le_div_iff₀ h').mpr (by linarith)

theorem quotient_lower {T : Finset ℕ} {p s t : ℕ} (hp : p∈T)
    (pos : ∀ q∈T,0<q) (hs : 0<s) (sub : (s:ℚ) * abundance T < t) :
    s/(t-s)+1 ≤ p := by
  have ap := abundance_ge_one pos
  have sp : (s:ℚ) ≤ s * abundance T := by
    simpa using mul_le_mul_of_nonneg_left ap (show (0:ℚ) ≤ s by positivity)
  have st : s<t := by exact_mod_cast sp.trans_lt sub
  have ppos : (0:ℚ) < p := by exact_mod_cast pos p hp
  have tail := abundance_ge_one (T:=T.erase p) (fun q hq => pos q (mem_of_mem_erase hq))
  rw [abundance_split hp] at sub
  have fac : (0:ℚ) ≤ ((p:ℚ)+1)/p := by positivity
  have lb := mul_le_mul_of_nonneg_left
    (show ((p:ℚ)+1)/p ≤ ((p:ℚ)+1)/p * abundance (T.erase p) by
      simpa using mul_le_mul_of_nonneg_left tail fac) (show (0:ℚ) ≤ s by positivity)
  have sineq := lb.trans_lt sub
  rw [← mul_div_assoc, div_lt_iff₀ ppos] at sineq
  have num : (s:ℚ) < (t-s:ℕ)* (p:ℚ) := by rw [Nat.cast_sub st.le]; nlinarith
  have hn : s < p*(t-s) := by rw [mul_comm]; exact_mod_cast num
  exact (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt st)).mpr hn

theorem coarse_cut {P X : Finset ℕ} (hX : X⊆P) (hpr : ∀ p∈P,p.Prime ∧ 3<p)
    (budget : ternary P ≤ 6)
    (labels : ∀ r, 3<r → (∑ p∈P,cost p r) ≤ if r∈P then 1 else 0)
    {s t m c : ℕ} (cm : c = (free X).card+(6-ternary X)) (hm : 5 ≤ m)
    (hlo : ∀ q∈P\X, m ≤ q)
    (cap : (D+1)*s*(m+1)^(c+1) < D*t*(m-1)^c*(m-3)) :
    strictGap s t (P\X) := by
  have m5 : (5:ℚ) ≤ m := by exact_mod_cast hm
  have cv : (((D:ℚ)+1)*s*((m:ℚ)+1)^(c+1)) < (D:ℚ)*t*((m:ℚ)-1)^c*((m:ℚ)-3) := by
    have m1 : 1 ≤ m := by omega
    have m3 : 3 ≤ m := by omega
    exact_mod_cast cap
  have den1 : (0:ℚ)<((m:ℚ)-1)^c := pow_pos (by linarith) _
  have den2 : (0:ℚ)<((m:ℚ)-3) := by linarith
  have cmp : ((D:ℚ)+1)*s*tailCap m c < (D:ℚ)*t := by
    rw [tailCap,div_pow,div_mul_div_comm,← mul_div_assoc,div_lt_iff₀ (mul_pos den1 den2)]
    rw [pow_succ] at cv
    linarith only [show (((D:ℚ)+1)*s)*(((m:ℚ)+1)^c*((m:ℚ)+1)) <
      (D:ℚ)*t*(((m:ℚ)-1)^c*((m:ℚ)-3)) by linarith only [cv]]
  have ub := coarse_tail hX hpr budget labels hm hlo
  rw [← cm] at ub
  unfold strictGap
  push_cast
  exact (mul_le_mul_of_nonneg_left ub (by positivity)).trans_lt cmp

theorem complete_step {P X : Finset ℕ} (hX : X⊆P) (hpr : ∀ p∈P,p.Prime ∧ 3<p)
    (budget : ternary P ≤ 6)
    (labels : ∀ r, 3<r → (∑ p∈P,cost p r) ≤ if r∈P then 1 else 0)
    {s t B minP c : ℕ} (hs : 0<s) (cm : c = (free X).card+(6-ternary X))
    (small : (D+1)*s < D*t) (B5 : 5 ≤ B)
    (cap : (D+1)*s*(B+1)^(c+1) < D*t*(B-1)^c*(B-3))
    (lb : ∀ p∈P\X,minP ≤ p)
    (child : ∀ p∈P\X, (∀ q∈P\X,p≤q) → max minP (s/(t-s)+1) ≤ p → p<B →
      ((s*(p+1):ℕ):ℚ)*abundance (P\insert p X) < (t*p:ℕ) →
      strictGap (s*(p+1)) (t*p) (P\insert p X))
    (sub : (s:ℚ)*abundance (P\X) < t) : strictGap s t (P\X) := by
  classical
  let T := P \ X
  have hTP : T ⊆ P := sdiff_subset
  rcases (T.eq_empty_or_nonempty) with empty | ne
  · change strictGap s t T
    simpa [strictGap,empty,abundance] using (show (((D+1)*s:ℕ):ℚ)<((D*t:ℕ):ℚ) by exact_mod_cast small)
  let p := T.min' ne
  have pm : p∈T := min'_mem _ _
  have least : ∀ q∈T,p≤q := fun q hq => min'_le _ _ hq
  by_cases b : B ≤ p
  · exact coarse_cut hX hpr budget labels cm B5 (fun q hq => b.trans (least q hq)) cap
  have npos (q) (hq : q∈T) : 0<q := by have := (hpr q (hTP hq)).2; omega
  have pl := quotient_lower pm npos hs sub
  have pe : P \ insert p X = T.erase p := by ext z; simp [T, and_assoc, and_comm]
  have posp : (0:ℚ)<p := by exact_mod_cast npos p pm
  have wt : (s:ℚ)*abundance T*(p:ℚ) = ((s*(p+1):ℕ):ℚ)*abundance (P\insert p X) := by
    rw [pe,abundance_split pm]
    push_cast
    field_simp
  have ch := child p pm least (max_le (lb p pm) pl) (lt_of_not_ge b) (by
    rw [← wt, Nat.cast_mul]
    exact mul_lt_mul_of_pos_right sub posp)
  unfold strictGap at ch ⊢
  change (((D+1:ℕ):ℚ)*s*abundance T) < _
  apply (mul_lt_mul_iff_left₀ posp).mp
  rw [Nat.cast_mul t p] at ch
  linarith only [show (((D+1:ℕ):ℚ)) * ((s:ℚ)*abundance T*(p:ℚ)) < (D:ℚ) * ((t:ℚ)*(p:ℚ)) by
    rw [wt]; simpa only [mul_assoc] using ch]

theorem update_labels {labels : List ℕ} {p : ℕ} {X : Finset ℕ}
    (ld : labels.Nodup) (leq : labels.toFinset = free X) (pX : p∉X)
    (newFree : free (insert p X) = insert p ((free X).filter (fun r => ¬r∣p+1))) :
    let ls := p::labels.filter (fun r => (p+1)%r != 0)
    ls.Nodup ∧ ls.toFinset = free (insert p X) := by
  intro ls
  have pn : p∉labels := by
    intro hp
    have h : p∈labels.toFinset := List.mem_toFinset.mpr hp
    exact pX (mem_filter.mp (leq ▸ h)).1
  constructor
  · apply List.nodup_cons.mpr
    exact ⟨fun hm => pn (List.mem_filter.mp hm).1,ld.filter _⟩
  · rw [newFree,← leq]
    ext r
    simp [ls,Nat.dvd_iff_mod_eq_zero]

theorem budget_update {X : Finset ℕ} {p j : ℕ} (pX : p∉X)
    (hj : j = cost p 3) :
    6-ternary X-j = 6-ternary (insert p X) := by
  simp only [ternary, sum_insert pX,hj]
  omega

theorem init_lower {P : Finset ℕ} (hpr : ∀ p∈P,p.Prime ∧ 3<p) : ∀ p∈P,5≤p := by
  intro p hp
  obtain ⟨pr,gt⟩ := hpr p hp
  have ne : p≠4 := by rintro rfl; exact absurd pr (by decide)
  omega

theorem original_gap {P : Finset ℕ} (hp : ∀ p∈P,p.Prime ∧ 3<p)
    (pass : (262144:ℚ)*abundance P < 374706 → strictGap 262144 374706 P) :
    let S := 262144*∏ p∈P,(p+1)
    let K := 374706*∏ p∈P,p
    S<K → (2^30+1)*S < 2^30*K := by
  intro S K less
  have pos : 0 < ∏ p∈P,(p:ℚ) := prod_pos fun p h => by exact_mod_cast (hp p h).1.pos
  have aeq : abundance P = (∏ p∈P,((p:ℚ)+1))/(∏ p∈P,(p:ℚ)) := by
    rw [abundance,prod_div_distrib]
  have ss : (S:ℚ) = 262144*∏ p∈P,((p:ℚ)+1) := by simp [S]
  have kk : (K:ℚ) = 374706*∏ p∈P,(p:ℚ) := by simp [K]
  have lessR : (S:ℚ)<K := by exact_mod_cast less
  rw [ss,kk] at lessR
  have gap := pass (by rwa [aeq,← mul_div_assoc,div_lt_iff₀ pos])
  unfold strictGap at gap
  rw [aeq,← mul_div_assoc,div_lt_iff₀ pos] at gap
  have goalR : (((D+1:ℕ):ℚ))*S < (D:ℚ)*K := by
    rw [ss,kk]
    simpa only [D, mul_assoc, Nat.cast_ofNat] using gap
  exact_mod_cast goalR

theorem nextfactor {P X : Finset ℕ} {p : ℕ} (hx : X ⊆ P)
    (hpr : ∀ q ∈ P, q.Prime ∧ 3<q) (budget : (∑ q∈P,cost q 3) ≤ 6)
    (labels : ∀ r, 3<r → (∑ q∈P,cost q r) ≤ if r∈P then 1 else 0)
    (hp : p ∈ P \ X) (hmin : ∀ q ∈ P \ X, p ≤ q) :
    ∃ U ⊆ free X, ∃ i j : ℕ, U = (free X).filter (fun r => r ∣ p+1) ∧ j=cost p 3 ∧
      0 < i ∧ j+(∑ q∈X,cost q 3) ≤ 6 ∧
      p+1 = 2^i*3^j*(∏ r∈U,r) := by
  classical
  let U := (p+1).primeFactors.filter fun r => 3 < r
  obtain ⟨hpP,hpX⟩ := mem_sdiff.mp hp
  obtain ⟨pp,p3⟩ := hpr p hpP
  have oddp := pp.odd_of_ne_two (by omega)
  have two : 2 ∣ p+1 := by obtain ⟨u,hu⟩ := oddp; omega
  have inside {r : ℕ} (hu : r∈U) : r∈free X ∧ cost p r=1 := by
    obtain ⟨hr,r3⟩ := mem_filter.mp hu
    have prime := Nat.prime_of_mem_primeFactors hr
    have dv := Nat.dvd_of_mem_primeFactors hr
    obtain ⟨forced,uniq⟩ := label_facts labels prime r3
    have rP := forced p hpP dv
    have dv₂ := (prime.odd_of_ne_two (by omega)).coprime_two_left.mul_dvd_of_dvd_of_dvd two dv
    have le := Nat.le_of_dvd (by omega : 0<p+1) dv₂
    have rX : r∈X := by
      by_contra hn
      have := hmin r (mem_sdiff.mpr ⟨rP,hn⟩)
      omega
    have u := labels r r3
    rw [if_pos rP] at u
    have l := single_le_sum (f:=fun q => cost q r) (fun _ _ => Nat.zero_le _) hpP
    have pos : 0<cost p r := prime.factorization_pos_of_dvd (by omega) dv
    refine ⟨mem_filter.mpr ⟨rX,?_⟩,by omega⟩
    intro q hq hd
    exact hpX (uniq q (hx hq) p hpP hd dv ▸ hq)
  have identified : U = (free X).filter (fun r => r ∣ p+1) := by
    ext r
    constructor
    · intro hr
      exact mem_filter.mpr ⟨(inside hr).1,Nat.dvd_of_mem_primeFactors (mem_filter.mp hr).1⟩
    · intro hr
      obtain ⟨hf,dv⟩ := mem_filter.mp hr
      obtain ⟨pr,gt⟩ := hpr r (hx (mem_filter.mp hf).1)
      exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩,gt⟩
  refine ⟨U,fun _ hr => (inside hr).1,cost p 2,cost p 3,identified,rfl,
    Nat.prime_two.factorization_pos_of_dvd (by omega) two,?_,?_⟩
  · have sub : insert p X ⊆ P := insert_subset hpP hx
    have h := (sum_le_sum_of_subset_of_nonneg (f:=fun q => cost q 3) sub (fun _ _ _ => Nat.zero_le _)).trans budget
    rwa [sum_insert hpX] at h
  · let S := insert 2 (insert 3 U)
    have cover : (p+1).primeFactors ⊆ S := by
      intro r hr
      by_cases h : 3<r
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨hr,h⟩))
      · have low := (Nat.prime_of_mem_primeFactors hr).two_le
        rcases (by omega : r=2 ∨ r=3) with rfl | rfl <;> simp [S]
    have n3 : 3 ∉ U := fun h => (lt_irrefl 3) (mem_filter.mp h).2
    have n2 : 2 ∉ insert 3 U := by
      simp only [mem_insert, Nat.reduceEqDiff, false_or]
      exact fun h => (by have := (mem_filter.mp h).2; omega)
    calc
      p+1 = ∏ r∈(p+1).primeFactors,r^cost p r := Nat.prod_primeFactors_pow_factorization (by omega)
      _ = ∏ r∈S,r^cost p r := by
        apply prod_subset cover
        intro r _ hr
        have hz : (p+1).factorization r = 0 := Finsupp.notMem_support_iff.mp (by simpa using hr)
        simp [cost,hz]
      _ = _ := by
        unfold S
        rw [prod_insert n2,prod_insert n3,mul_assoc]
        have eq : (∏ r∈U,r^cost p r) = ∏ r∈U,r :=
          prod_congr rfl (fun r hr => by simp [(inside hr).2])
        rw [eq]

theorem free_insert {X U : Finset ℕ} {p : ℕ} (hpp : p.Prime) (h3 : 3 < p)
    (hX : ∀ q ∈ X, q.Prime ∧ 3<q ∧ q<p)
    (idU : U = (free X).filter fun r => r ∣ p+1) :
    free (insert p X) = insert p (free X \ U) := by
  classical
  have no (q : ℕ) (hq : q ∈ insert p X) : ¬p ∣ q+1 := by
    rcases mem_insert.mp hq with rfl | hq
    · intro h
      exact hpp.not_dvd_one ((Nat.dvd_add_left (dvd_refl q)).mp (by simpa [add_comm] using h))
    · obtain ⟨pr,gt,lt⟩ := hX q hq
      obtain ⟨u,hu⟩ := hpp.odd_of_ne_two (by omega)
      obtain ⟨v,hv⟩ := pr.odd_of_ne_two (by omega)
      intro dvd
      have := Nat.le_of_dvd (by omega : 0 < q+1) dvd
      omega
  ext r
  by_cases hr : r=p
  · subst r
    exact iff_of_true (mem_filter.mpr ⟨mem_insert_self ..,no⟩) (mem_insert_self ..)
  · simp only [idU,free,mem_filter,forall_mem_insert]
    simp only [mem_insert,hr,false_or,mem_sdiff,mem_filter]
    tauto

def isBanned (p : ℕ) : Bool :=
  p == 3 || p == 7 || p == 11 || p == 13 || p == 17 || p == 29 || p == 31 ||
  p == 41 || p == 43 || p == 47 || p == 67 || p == 83 || p == 257 || p == 331 || p == 661

def forcedNext (minP : ℕ) : ℕ :=
  if minP ≤ 5 then 5 else
  if minP ≤ 19 then 19 else
  if minP ≤ 23 then 23 else
  if minP ≤ 37 then 37 else
  if minP ≤ 73 then 73 else 0

def capOK (m s t c : ℕ) : Bool :=
  decide ((2^30+1)*s*(m+1)^(c+1) < 2^30*t*(m-1)^c*(m-3))

def supportProducts (B : ℕ) : List ℕ → ℕ → List ℕ
  | [], u => [u]
  | r :: rs, u =>
    supportProducts B rs u ++
      (if 2*(u*r) ≤ B+1 then supportProducts B rs (u*r) else [])

def coprimeOrDivides (p v : ℕ) : Bool :=
  let g := p.gcd v
  g == 1 || g == p

def possiblePrime (p : ℕ) : Bool :=
  ([82213816233447096045349834808673886431189890842184866681347458484546779830272554419281794457511724290671974584908357285, 8745432458253645, 335385435, 4845, 255, 3] : List ℕ).all (coprimeOrDivides p)

def powersFor (low B u : ℕ) : List ℕ :=
  let start := max 1 (low.log2 - u.log2)
  let stop := ((B+1)/u).log2 + 1
  (List.range (stop-start)).map (fun k => 2^(start+k)*u-1)

def options (low B budget : ℕ) (labels : List ℕ) : List (ℕ × ℕ) :=
  (supportProducts B labels 1).flatMap fun v =>
    (List.range (budget+1)).flatMap fun j =>
      ((powersFor low B (v*3^j)).filter fun p =>
        low ≤ p && p ≤ B && !isBanned p && possiblePrime p).map fun p => (p,j)

theorem mem_supportProducts {B : ℕ} (labels : List ℕ) (test : ℕ → Bool)
    (pos : ∀ r ∈ labels, 0 < r) (u : ℕ)
    (leB : 2*(u*(labels.filter test).prod) ≤ B+1) :
    u*(labels.filter test).prod ∈ supportProducts B labels u := by
  induction labels generalizing u with
  | nil => simp [supportProducts]
  | cons r rs ih =>
    have prs : ∀ x ∈ rs, 0 < x := fun x hx => pos x (List.mem_cons_of_mem _ hx)
    by_cases hr : test r = true
    · simp [hr,← Nat.mul_assoc] at leB ⊢
      have pv : 0 < (rs.filter test).prod := List.prod_pos (fun x hx =>
        prs x (List.mem_filter.mp hx).1)
      have small := Nat.le_mul_of_pos_right (u*r) pv
      have full : 2*((u*r)*(rs.filter test).prod) ≤ B+1 := by simpa only [Nat.mul_assoc] using leB
      have hbound : 2*(u*r) ≤ B+1 := (Nat.mul_le_mul_left 2 small).trans full
      exact List.mem_append_right _ (by simpa only [if_pos hbound] using ih prs (u*r) full)
    · simp [hr] at leB ⊢
      exact List.mem_append_left _ (ih prs u leB)

private theorem log2_mul_pow (u i : ℕ) (hu : 0<u) :
    Nat.log 2 (2^i*u) = Nat.log 2 u + i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, mul_right_comm (2^i) 2 u,
      Nat.log_mul_base (by decide) (by positivity), ih]
    omega

theorem mem_powersFor {p low B u i : ℕ} (hu : 0<u) (hi : 1 ≤ i)
    (hp : p+1 = 2^i*u) (hlo : low ≤ p) (hhi : p ≤ B) :
    p ∈ powersFor low B u := by
  let start := max 1 (low.log2-u.log2)
  have lowLog := Nat.log_mono_right (b:=2) (show low ≤ 2^i*u by omega)
  rw [log2_mul_pow u i hu] at lowLog
  have hs : start ≤ i := by
    dsimp [start]
    simp only [Nat.log2_eq_log_two]
    omega
  have hdiv : 2^i ≤ (B+1)/u := (Nat.le_div_iff_mul_le hu).mpr (by omega)
  have hstop := Nat.le_log_of_pow_le (by decide : 1<2) hdiv
  rw [← Nat.log2_eq_log_two] at hstop
  apply List.mem_map.mpr
  refine ⟨i-start, List.mem_range.mpr ?_, ?_⟩
  · change i-start < ((B+1)/u).log2+1-start
    omega
  · change 2^(start+(i-start))*u-1 = p
    rw [Nat.add_sub_of_le hs, ← hp]
    omega

theorem mem_options {p low B i j budget : ℕ} {labels : List ℕ}
    (test : ℕ → Bool) (pos : ∀ r ∈ labels, 0<r) (hlo : low ≤ p) (hhi : p ≤ B)
    (hi : 1 ≤ i) (hj : j ≤ budget)
    (eq : p+1 = 2^i * ((labels.filter test).prod * 3^j))
    (hban : isBanned p = false) (pass : possiblePrime p = true) :
    (p,j) ∈ options low B budget labels := by
  let v := (labels.filter test).prod
  have hv : 0<v := List.prod_pos (fun x hx => pos x (List.mem_filter.mp hx).1)
  have h3 : 1 ≤ 3^j := Nat.one_le_pow _ _ (by decide)
  have h2 : 2 ≤ 2^i := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hi
    rw [hk,pow_add]
    have := Nat.one_le_pow k 2 (by decide)
    omega
  change p+1 = 2^i*(v*3^j) at eq
  have hv2 : 2*v ≤ p+1 := calc
    2*v ≤ 2^i*(v*3^j) := Nat.mul_le_mul h2 (Nat.le_mul_of_pos_right v h3)
    _ = p+1 := eq.symm
  have hmem : v ∈ supportProducts B labels 1 := by
    simpa [v] using mem_supportProducts labels test pos 1 (by simpa [v] using hv2.trans (Nat.succ_le_succ hhi))
  apply List.mem_flatMap.mpr
  refine ⟨v,hmem,List.mem_flatMap.mpr ⟨j,List.mem_range.mpr (by omega), ?_⟩⟩
  apply List.mem_map.mpr
  exact ⟨p,List.mem_filter.mpr ⟨mem_powersFor (Nat.mul_pos hv (by positivity)) hi eq hlo hhi,
    by simp [hlo,hhi,hban,pass]⟩,rfl⟩

theorem possiblePrime_of_prime {p : ℕ} (hp : p.Prime) : possiblePrime p = true := by
  have gcd_options (v : ℕ) : p.gcd v=1 ∨ p.gcd v=p :=
    (Nat.dvd_prime hp).mp (Nat.gcd_dvd_left p v)
  simp only [possiblePrime, List.all_eq_true, coprimeOrDivides, Bool.or_eq_true, beq_iff_eq]
  intro v _
  exact gcd_options v

private theorem linear_power (x u : ℚ) (hu : 0 ≤ u) (hx : u ≤ x) (n : ℕ) :
    (x-n*u)*x^n ≤ x*(x-u)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ]
    have x0 := hu.trans hx
    have non : 0 ≤ (n:ℚ)*u^2*x^n := by positivity
    have old := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hx)
    nlinarith only [non,old]

theorem linear_cap {m c D s t : ℕ} (hm : 5 ≤ m)
    (h : (D+1)*s*(m+1) < D*t*(m-2*c-3)) :
    (D+1)*s*(m+1)^(c+1) < D*t*(m-1)^c*(m-3) := by
  have hz : 0 < m-2*c-3 := by by_contra! h0; rw [show m-2*c-3=0 by omega] at h; omega
  have hm' : 2*c+3 < m := by omega
  let x : ℚ := (m:ℚ)+1
  let l : ℚ := (D+1)*s
  let r : ℚ := (D:ℚ)*t
  have m5 : (5:ℚ) ≤ m := by exact_mod_cast hm
  have xpos : 0 < x := by dsimp [x]; linarith
  have rpos : 0 ≤ r := by dsimp [r]; positivity
  have power := linear_power x 2 (by norm_num) (by dsimp [x]; linarith) c
  have prodle : (x-2*c-4)*x^(c+1) ≤ x*(x-2)^c*(x-4) := by
    have prod := mul_le_mul_of_nonneg_right power (show 0 ≤ x-4 by dsimp [x]; linarith)
    have non : 0 ≤ 8*(c:ℚ)*x^c := by positivity
    rw [pow_succ]
    nlinarith only [prod,non]
  have diff : (↑(m-2*c-3):ℚ) = x-2*c-4 := by
    have hc : 2*c ≤ m := by omega
    have h3 : 3 ≤ m-2*c := by omega
    push_cast [Nat.cast_sub h3,Nat.cast_sub hc]
    dsimp only [x]
    ring
  have lin : l*x < r*(x-2*c-4) := by
    rw [←diff]
    dsimp [l,r,x]
    exact_mod_cast h
  have lhs := mul_lt_mul_of_pos_right lin (pow_pos xpos (c+1))
  have rhs := mul_le_mul_of_nonneg_left prodle rpos
  have cut : l*x^(c+1) < r*(x-2)^c*(x-4) := by
    apply (mul_lt_mul_iff_left₀ xpos).mp
    nlinarith only [lhs,rhs]
  have hx2 : x-2=(m:ℚ)-1 := by dsimp [x]; ring
  have hx4 : x-4=(m:ℚ)-3 := by dsimp [x]; ring
  rw [hx2,hx4] at cut
  dsimp only [l,r,x] at cut
  have m1 : 1 ≤ m := by omega
  have m3 : 3 ≤ m := by omega
  exact_mod_cast cut

def exactCut (s t c : ℕ) : ℕ :=
  (2^30*t*(2*c+3)+(2^30+1)*s)/(2^30*t-(2^30+1)*s)+1

theorem exactCut_cap {s t c m : ℕ} (hm : 5 ≤ m)
    (gap : (2^30+1)*s < 2^30*t) (hc : exactCut s t c ≤ m) : capOK m s t c = true := by
  let L := (2^30+1)*s
  let R := 2^30*t
  have g : L<R := gap
  have q : (R*(2*c+3)+L)/(R-L) < m := hc
  have lt := (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt g)).mp q
  have exactR : (R-L)+L=R := by omega
  have mR : m*R = m*(R-L)+m*L := by rw [← Nat.mul_add,exactR]
  have mlarge : 2*c+3 < m := by
    by_contra! le
    have b := Nat.mul_le_mul_left R le
    nlinarith only [b,lt,mR]
  have diff : (m-2*c-3) + (2*c+3) = m := by omega
  have rsum := congrArg (fun x : ℕ => R*x) diff
  rw [Nat.mul_add] at rsum
  have lin : L*(m+1) < R*(m-2*c-3) := by nlinarith only [rsum,lt,mR]
  exact decide_eq_true (linear_cap hm lin)

def linearReplay : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _, _ => false
  | f+1,s,t,minP,b,ls =>
    if t ≤ s then true else if 2^30*t ≤ (2^30+1)*s then false else
    let lo := max minP (s/(t-s)+1)
    let m0 := forcedNext minP
    let B := if m0 = 0 then exactCut s t (ls.length+b) else m0 + 1
    if B ≤ lo then true else
    (options lo (B-1) b ls).all fun pj =>
      linearReplay f (s*(pj.1+1)) (t*pj.1) (pj.1+1) (b-pj.2)
        (pj.1 :: ls.filter (fun r => (pj.1+1)%r != 0))

theorem forcedNext_spec {P : Finset ℕ} (h5 : 5 ∈ P) (h19 : 19 ∈ P) (h23 : 23 ∈ P)
    (h37 : 37 ∈ P) (h73 : 73 ∈ P) {minP : ℕ} (hm0 : forcedNext minP ≠ 0) :
    forcedNext minP ∈ P ∧ minP ≤ forcedNext minP := by
  unfold forcedNext at hm0 ⊢
  split_ifs at hm0 ⊢ with h1 h2 h3 h4 h5'
  · exact ⟨h5, h1⟩
  · exact ⟨h19, h2⟩
  · exact ⟨h23, h3⟩
  · exact ⟨h37, h4⟩
  · exact ⟨h73, h5'⟩
  · exact absurd rfl hm0

theorem linear_replay_sound
    (opt : ∀ {low B b : ℕ} {ls : List ℕ} {U : Finset ℕ} {p i j : ℕ},
      ls.Nodup → (∀ r ∈ ls,0 < r) → U ⊆ ls.toFinset → 0 < i → j ≤ b →
      p+1 = 2^i*3^j*(∏ r ∈ U,r) → p.Prime → 3 < p → isBanned p = false →
      low ≤ p → p ≤ B → (p,j)∈options low B b ls)
    {P : Finset ℕ} (hp : ∀ p ∈ P,p.Prime ∧ 3 < p) (tern : ternary P ≤ 6)
    (labels : ∀ r, 3 < r → (∑ p ∈ P,cost p r) ≤ if r ∈ P then 1 else 0)
    (noban : ∀ p ∈ P, isBanned p = false)
    (h5 : 5 ∈ P) (h19 : 19 ∈ P) (h23 : 23 ∈ P) (h37 : 37 ∈ P) (h73 : 73 ∈ P)
    (fuel : ℕ) (s t minP b : ℕ) (ls : List ℕ) (X : Finset ℕ)
    (hx : X ⊆ P) (hpref : ∀ r ∈ X,r < minP) (hres : ∀ r ∈ P\X,minP ≤ r)
    (min5 : 5≤ minP) (hs : 0 < s) (hb : b=6-ternary X)
    (hls : ls.toFinset=free X) (nodup : ls.Nodup)
    (run : linearReplay fuel s t minP b ls = true)
    (sub : (s:ℚ)*abundance (P\X) < t) : strictGap s t (P\X) := by
  induction fuel generalizing s t minP b ls X with
  | zero => simp [linearReplay] at run
  | succ fuel ih =>
    have one := abundance_ge_one (T:=P\X) (fun q hq => (hp q (mem_sdiff.mp hq).1).1.pos)
    have lowprod : (s:ℚ) ≤ (s:ℚ)*abundance (P\X) := by
      simpa using mul_le_mul_of_nonneg_left one (by positivity : (0:ℚ) ≤ s)
    have st : s < t := by exact_mod_cast lowprod.trans_lt sub
    simp only [linearReplay,if_neg (not_le_of_gt st)] at run
    split at run
    · contradiction
    next small =>
      let lo := max minP (s/(t-s)+1)
      let c := ls.length+b
      have lo5 : 5≤ lo := min5.trans (le_max_left ..)
      have cval : c=(free X).card+(6-ternary X) := by
        rw [←hls,List.toFinset_card_of_nodup nodup,←hb]
      let m0 := forcedNext minP
      let B := if m0 = 0 then exactCut s t c else m0 + 1
      have step_rec : (options lo (B-1) b ls).all (fun pj =>
            linearReplay fuel (s*(pj.1+1)) (t*pj.1) (pj.1+1) (b-pj.2)
              (pj.1 :: ls.filter (fun r => (pj.1+1)%r != 0))) = true →
          ∀ p ∈ P\X, (∀ q ∈ P\X, p ≤ q) → lo ≤ p → p < B →
            ((s*(p+1):ℕ):ℚ)*abundance (P\insert p X) < (t*p:ℕ) →
            strictGap (s*(p+1)) (t*p) (P\insert p X) := by
        intro hr p pm least lop pB tailSub
        obtain ⟨pP,pX⟩ := mem_sdiff.mp pm
        have pp := hp p pP
        obtain ⟨U,Usub,i,j,Uid,jid,ipos,jcap,fact⟩ := nextfactor hx hp tern labels pm least
        have poss : ∀ r ∈ ls,0 < r := by
          intro r hm
          have hm' : r ∈ free X := hls ▸ List.mem_toFinset.mpr hm
          exact (hp r (hx (mem_filter.mp hm').1)).1.pos
        have jb : j ≤ b := by change j+ternary X ≤ 6 at jcap; omega
        have op : (p,j) ∈ options lo (B-1) b ls := opt nodup poss (hls ▸ Usub) ipos jb
          fact pp.1 pp.2 (noban p pP) lop (by omega)
        have fnew := free_insert pp.1 pp.2 (fun q hq =>
          ⟨(hp q (hx hq)).1,(hp q (hx hq)).2,(hpref q hq).trans_le (hres p pm)⟩) Uid
        have ds : free X \ U = (free X).filter fun r => ¬r∣p+1 := by
          ext r
          simp only [Uid,mem_sdiff,mem_filter]
          tauto
        rw [ds] at fnew
        obtain ⟨nd,lsnew⟩ := update_labels nodup hls pX fnew
        apply ih (s*(p+1)) (t*p) (p+1) (b-j) _ (insert p X)
          (insert_subset pP hx) _ _ (by omega) (by positivity) _ lsnew nd
          (List.all_eq_true.mp hr (p,j) op) tailSub
        · intro q hq
          rcases mem_insert.mp hq with rfl | hq
          · omega
          · have := hpref q hq; have := hres p pm; omega
        · intro q hq
          obtain ⟨qp,qn⟩ := mem_sdiff.mp hq
          have qm : q ∈ P\X := mem_sdiff.mpr ⟨qp,fun h => qn (mem_insert_of_mem h)⟩
          have qne : q ≠ p := fun h => qn (mem_insert.mpr (Or.inl h))
          have := least q qm
          omega
        · rw [hb]
          exact budget_update pX jid
      by_cases hm0 : m0 = 0
      · have hBeq : B = exactCut s t c := if_pos hm0
        change (if B ≤ lo then true else _) = true at run
        by_cases done : B ≤ lo
        · have hB5 : 5 ≤ lo := lo5
          exact complete_step hx hp tern labels hs cval (lt_of_not_ge small) hB5
            (by simpa [D] using of_decide_eq_true (exactCut_cap hB5 (lt_of_not_ge small) (hBeq ▸ done))) hres
            (fun _ _ _ h₁ h₂ => False.elim (not_lt_of_ge h₁ h₂)) sub
        · have hB5 : 5 ≤ B := lo5.trans (le_of_not_ge done)
          rw [if_neg done] at run
          exact complete_step hx hp tern labels hs cval (lt_of_not_ge small) hB5
            (by simpa [D] using of_decide_eq_true (exactCut_cap hB5 (lt_of_not_ge small) (le_of_eq hBeq.symm))) hres
            (step_rec run) sub
      · have hm0_spec := forcedNext_spec h5 h19 h23 h37 h73 hm0
        have hm0X : m0 ∉ X := fun hx_mem => by have := hpref m0 hx_mem; omega
        have hm0T : m0 ∈ P \ X := mem_sdiff.mpr ⟨hm0_spec.1, hm0X⟩
        let T := P \ X
        have hTP : T ⊆ P := sdiff_subset
        have ne : T.Nonempty := ⟨m0, hm0T⟩
        let p := T.min' ne
        have pm : p ∈ T := min'_mem _ _
        have least : ∀ q ∈ T, p ≤ q := fun q hq => min'_le _ _ hq
        have hp_le_m0 : p ≤ m0 := least m0 hm0T
        have hBeq : B = m0 + 1 := if_neg hm0
        have pB : p < B := by omega
        have npos (q) (hq : q ∈ T) : 0 < q := by have := (hp q (hTP hq)).2; omega
        have pl := quotient_lower pm npos hs sub
        have lop : lo ≤ p := max_le (hres p pm) pl
        by_cases done : B ≤ lo
        · exfalso; omega
        · change (if B ≤ lo then true else _) = true at run
          rw [if_neg done] at run
          have pe : P \ insert p X = T.erase p := by ext z; simp [T, and_assoc, and_comm]
          have posp : (0:ℚ)<p := by exact_mod_cast npos p pm
          have wt : (s:ℚ)*abundance T*(p:ℚ) = ((s*(p+1):ℕ):ℚ)*abundance (P\insert p X) := by
            rw [pe,abundance_split pm]
            push_cast
            field_simp
          have ch := step_rec run p pm least lop pB (by
            rw [← wt, Nat.cast_mul]
            exact mul_lt_mul_of_pos_right sub posp)
          unfold strictGap at ch ⊢
          change (((D+1:ℕ):ℚ)*s*abundance T) < _
          apply (mul_lt_mul_iff_left₀ posp).mp
          rw [Nat.cast_mul t p] at ch
          linarith only [show (((D+1:ℕ):ℚ)) * ((s:ℚ)*abundance T*(p:ℚ)) < (D:ℚ) * ((t:ℚ)*(p:ℚ)) by
            rw [wt]; simpa only [mul_assoc] using ch]

theorem linear_replay_implies_gap (checked : linearReplay 32 262144 374706 5 6 [] = true) :
    ∀ P : Finset ℕ,
    ((∀ p ∈ P, p.Prime ∧ 3<p) ∧
     (∑ p ∈ P,(p+1).factorization 3) ≤ 6 ∧
     ∀ r, 3<r → (∑ p ∈ P,(p+1).factorization r) ≤ if r ∈ P then 1 else 0) →
    (∀ p ∈ P, isBanned p = false) →
    5 ∈ P → 19 ∈ P → 23 ∈ P → 37 ∈ P → 73 ∈ P →
    let S := 262144*∏ p ∈ P,(p+1)
    let K := 374706*∏ p ∈ P,p
    S<K → (2^30+1)*S < 2^30*K := by
  classical
  intro P cond noban h5 h19 h23 h37 h73
  obtain ⟨hp,budget,ledger⟩ := cond
  apply original_gap hp
  intro sub
  have opt {low B b : ℕ} {ls : List ℕ} {U : Finset ℕ} {p i j : ℕ}
      (nd : ls.Nodup) (pos : ∀ r∈ls,0<r) (us : U⊆ls.toFinset) (ipos : 0 < i) (jb : j ≤ b)
      (f : p+1=2^i*3^j*(∏ r∈U,r)) (pp : p.Prime) (_p3 : 3<p) (hban : isBanned p = false)
      (lo : low ≤ p) (hi : p ≤ B) : (p,j)∈options low B b ls := by
    let test := fun r => decide (r∈U)
    have eqset : (ls.filter test).toFinset = U := by
      ext r
      simp only [List.mem_toFinset,List.mem_filter,test,decide_eq_true_eq]
      exact ⟨And.right,fun hu => ⟨List.mem_toFinset.mp (us hu),hu⟩⟩
    have hmap := List.prod_toFinset (fun x : ℕ => x) (nd.filter test)
    rw [eqset] at hmap
    have eqprod : (∏ r∈U,r)=(ls.filter test).prod := by simpa using hmap
    apply mem_options test pos lo hi ipos jb _ hban (possiblePrime_of_prime pp)
    rw [←eqprod,f]
    ring
  have raw := linear_replay_sound @opt hp budget ledger noban h5 h19 h23 h37 h73 32 262144 374706 5 6 [] ∅
    (empty_subset _) (by simp) (by simpa using init_lower hp)
    (by decide) (by decide) (by simp [ternary]) (by simp [free]) (by simp) checked
  simpa using raw (by simpa using sub)

end OMA.SupportGap

namespace OMA.SupportGap.LinearCertificate

abbrev BranchState := Nat × Nat × Nat × Nat × List Nat

def statePass (fuel : Nat) (st : BranchState) : Bool :=
  linearReplay fuel st.1 st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2

def childState (st : BranchState) (key : Nat × Nat) : BranchState :=
  let (s,t,_,budget,labels) := st
  (s*(key.1+1), t*key.1, key.1+1, budget-key.2,
    key.1 :: labels.filter (fun r => (key.1+1)%r != 0))

def nextKeys (st : BranchState) : Option (List (Nat × Nat)) :=
  let (s,t,minP,b,ls) := st
  if t ≤ s then some [] else if 2^30*t ≤ (2^30+1)*s then none else
  let lo := max minP (s/(t-s)+1)
  let m0 := forcedNext minP
  let B := if m0 = 0 then exactCut s t (ls.length+b) else m0 + 1
  if B ≤ lo then some [] else some (options lo (B-1) b ls)

theorem composeKeys {fuel : Nat} {st : BranchState} {ks : List (Nat × Nat)}
    (eq : nextKeys st = some ks) (sub : ∀ k ∈ ks, statePass fuel (childState st k) = true) :
    statePass (fuel+1) st = true := by
  obtain ⟨s,t,minP,b,ls⟩ := st
  unfold nextKeys at eq
  dsimp only at eq
  simp only [statePass, linearReplay]
  split
  · rfl
  · rename_i openUpper
    rw [if_neg openUpper] at eq
    split
    · rename_i gap
      simp only [if_pos gap] at eq
      contradiction
    · rename_i gap
      rw [if_neg gap] at eq
      by_cases more : (if forcedNext minP = 0 then exactCut s t (ls.length+b) else forcedNext minP + 1) ≤ max minP (s/(t-s)+1)
      · simp only [if_pos more]
      · simp only [if_neg more] at eq ⊢
        obtain rfl := Option.some.inj eq
        exact List.all_eq_true.mpr (fun k hk => sub k hk)

end OMA.SupportGap.LinearCertificate

namespace OMA.SupportGap.LinearCertificate.Generated
private def childrenOK (fuel : Nat) (st : BranchState) : List (Nat × Nat) → Prop
  | [] => True
  | k :: ks => statePass fuel (childState st k) = true ∧ childrenOK fuel st ks
private def light (fuel : Nat) (s : BranchState) (heavy : List (Nat × Nat)) : Bool :=
  match nextKeys s with
  | none => false
  | some ks => ks.all fun k => heavy.contains k || statePass fuel (childState s k)
private theorem children_sound {fuel : Nat} {s : BranchState} {ks : List (Nat × Nat)}
    (ok : childrenOK fuel s ks) : ∀ k ∈ ks, statePass fuel (childState s k) = true := by
  intro k hk
  induction ks with
  | nil => contradiction
  | cons u us ih =>
    rcases List.mem_cons.mp hk with e | hs
    · subst k; exact ok.1
    · exact ih ok.2 hs
private theorem verify {fuel : Nat} {s : BranchState} (heavy : List (Nat × Nat))
    (l : light fuel s heavy = true) (ok : childrenOK fuel s heavy) : statePass (fuel+1) s = true := by
  cases eq : nextKeys s with
  | none => simp [light,eq] at l
  | some ks =>
    apply composeKeys eq
    intro k hk
    have h := List.all_eq_true.mp (by simpa only [light,eq] using l :
      ks.all (fun k => heavy.contains k || statePass fuel (childState s k)) = true) k hk
    by_cases member : k ∈ heavy
    · exact children_sound ok k member
    · simpa [member] using h
private def v0 : BranchState := (47231672035280871621371776001491743476905480846747883274240,47231908933728162603996736303191507546646561902278619922170,524288,0,[524287,388111,149503,131071,16381,1093,283])
private def v1 : BranchState := (90087265081941359751456787112220274881182634061332480,90087888758882372830142147913626520487150285821083910,388112,0,[388111,149503,131071,16381,1093,283])
private def v2 : BranchState := (232116670141457516777262200375716996334003159040,232118875164276129329346882499147203988421574810,149504,0,[149503,131071,16381,1093,283,191,127])
private def v3 : BranchState := (1552578326609706207039692585989117323509760,1552603460561166861730847424460694460903270,131072,0,[131071,16381,1093,283,191,127,73])
private def v4 : BranchState := (115151629327988689963719919717640853650071879680,115151940859440062633991760929976326081812826090,131072,0,[131071,74167,16381,1093,283,191])
private def v5 : BranchState := (878537211059484023771056516400458172989440,878546290632100637318642269685714811680790,74168,0,[74167,16381,1093,283,191])
private def v6 : BranchState := (245414478164190343632978364311182887963634075070451175915520,245414510273411173984973768700268741949785544918569618155990,4194272,0,[4194271,524287,71881,16381,1093,191,73])
private def v7 : BranchState := (58511817584598791788653278640770767361686146027356160,58511839190507998645050300445600377741396668197779690,524288,0,[524287,131071,71881,16381,1093,191,73])
private def v8 : BranchState := (111602435273358901574427182466069731448528568320,111602689348597235188075043717659178544187950870,131072,0,[131071,71881,16381,1093,191,73])
private def v9 : BranchState := (851459009348746502490441760757978297794560,851467443970040933448856297103548294772970,71882,0,[71881,16381,1093,191,73])
private def v10 : BranchState := (11845232594373368889157810867226542080,11845514725310456635951869021070217370,16382,0,[16381,1093,283,191,127,73])
private def v11 : BranchState := (723063886849796660307521112637440,723125250308922326839134913684770,8192,0,[8191,1093,283,191,127,73])
private def v12 : BranchState := (88264634625219318885195448320,88282902003286818073389685470,1094,0,[1093,283,191,127,73])
private def v13 : BranchState := (80680653222321132436193280,80771182070710721018654790,548,0,[547,283,191,127,73])
private def v14 : BranchState := (147227469383797686927360,147662124443712469869570,284,0,[283,191,137,127,73])
private def v15 : BranchState := (518406582337315799040,521774291320538762790,192,0,[191,137,127,73,71])
private def v16 : BranchState := (2700034283006853120,2731802572358841690,138,1,[137,127,73,71])
private def v17 : BranchState := (19565465818890240,19940164761743370,128,2,[127,73,71,23])
private def v18 : BranchState := (152855201710080,157009171352310,74,2,[73,71,23])
private def v19 : BranchState := (2065610833920,2150810566470,72,2,[71,37,23])
private def v20 : BranchState := (219804390911021898792960,220154795645152019042970,368,0,[367,211,191,127,73])
private def v21 : BranchState := (597294540519081246720,599876827370986427910,212,0,[211,191,127,73,23])
private def v22 : BranchState := (2817427077920194560,2843018139198987810,192,0,[191,127,73,53,23])
private def v23 : BranchState := (5327654922411746475462339876901355520,5331342117338346187382273835791138910,6122,0,[6121,421,367,127,73])
private def v24 : BranchState := (870247455473986683348961103708160,870992013941896126022263328833710,3062,0,[3061,421,367,127,73])
private def v25 : BranchState := (284208835883078603314487623680,284544924515483869984404877110,1532,0,[1531,421,367,127,73])
private def v26 : BranchState := (185514905928902482581258240,185855600597964644013327810,422,0,[421,383,367,127,73])
private def v27 : BranchState := (439608781822043797585920,441462234199440959651610,384,0,[383,367,211,127,73])
private def v28 : BranchState := (1144814535994905722880,1152642909136921565670,368,1,[367,211,127,73])
private def v29 : BranchState := (3110909065203548160,3140716373670086010,212,1,[211,127,73,23])
private def v30 : BranchState := (14674099364167680,14884911723554910,128,1,[127,73,53,23])
private def v31 : BranchState := (114641401282560,117204029319330,74,1,[73,53,23])
private def v32 : BranchState := (1549208125440,1605534648210,54,1,[53,37,23])
private def v33 : BranchState := (2122988912640,2211396779610,74,4,[73,23])
private def v34 : BranchState := (28689039360,30293106570,38,4,[37,23])
private def v35 : BranchState := (754974720,818732610,24,4,[23,19])
private def v36 : BranchState := (31457280,35597070,20,5,[19])
private def v37 : BranchState := (1572864,1873530,6,5,[5])
private def v38 : BranchState := (262144,374706,5,6,[])
private def h0 : PLift (statePass 14 v0 = true) :=
  ⟨by decide +kernel⟩
private def h1 : PLift (statePass 15 v1 = true) :=
  ⟨verify [(524287,0)] (by decide +kernel) ⟨h0.down,trivial⟩⟩
private def h2 : PLift (statePass 16 v2 = true) :=
  ⟨verify [(388111,0)] (by decide +kernel) ⟨h1.down,trivial⟩⟩
private def h3 : PLift (statePass 17 v3 = true) :=
  ⟨verify [(149503,0)] (by decide +kernel) ⟨h2.down,trivial⟩⟩
private def h4 : PLift (statePass 16 v4 = true) :=
  ⟨by decide +kernel⟩
private def h5 : PLift (statePass 17 v5 = true) :=
  ⟨verify [(131071,0)] (by decide +kernel) ⟨h4.down,trivial⟩⟩
private def h6 : PLift (statePass 14 v6 = true) :=
  ⟨by decide +kernel⟩
private def h7 : PLift (statePass 15 v7 = true) :=
  ⟨verify [(4194271,0)] (by decide +kernel) ⟨h6.down,trivial⟩⟩
private def h8 : PLift (statePass 16 v8 = true) :=
  ⟨verify [(524287,0)] (by decide +kernel) ⟨h7.down,trivial⟩⟩
private def h9 : PLift (statePass 17 v9 = true) :=
  ⟨verify [(131071,0)] (by decide +kernel) ⟨h8.down,trivial⟩⟩
private def h10 : PLift (statePass 18 v10 = true) :=
  ⟨verify [(131071,0),(74167,0),(71881,0)] (by decide +kernel) ⟨h3.down,h5.down,h9.down,trivial⟩⟩
private def h11 : PLift (statePass 19 v11 = true) :=
  ⟨verify [(16381,0)] (by decide +kernel) ⟨h10.down,trivial⟩⟩
private def h12 : PLift (statePass 20 v12 = true) :=
  ⟨verify [(8191,0)] (by decide +kernel) ⟨h11.down,trivial⟩⟩
private def h13 : PLift (statePass 21 v13 = true) :=
  ⟨verify [(1093,0)] (by decide +kernel) ⟨h12.down,trivial⟩⟩
private def h14 : PLift (statePass 22 v14 = true) :=
  ⟨verify [(547,0)] (by decide +kernel) ⟨h13.down,trivial⟩⟩
private def h15 : PLift (statePass 23 v15 = true) :=
  ⟨verify [(283,0)] (by decide +kernel) ⟨h14.down,trivial⟩⟩
private def h16 : PLift (statePass 24 v16 = true) :=
  ⟨verify [(191,1)] (by decide +kernel) ⟨h15.down,trivial⟩⟩
private def h17 : PLift (statePass 25 v17 = true) :=
  ⟨verify [(137,1)] (by decide +kernel) ⟨h16.down,trivial⟩⟩
private def h18 : PLift (statePass 26 v18 = true) :=
  ⟨verify [(127,0)] (by decide +kernel) ⟨h17.down,trivial⟩⟩
private def h19 : PLift (statePass 27 v19 = true) :=
  ⟨verify [(73,0)] (by decide +kernel) ⟨h18.down,trivial⟩⟩
private def h20 : PLift (statePass 22 v20 = true) :=
  ⟨by decide +kernel⟩
private def h21 : PLift (statePass 23 v21 = true) :=
  ⟨verify [(367,0)] (by decide +kernel) ⟨h20.down,trivial⟩⟩
private def h22 : PLift (statePass 24 v22 = true) :=
  ⟨verify [(211,0)] (by decide +kernel) ⟨h21.down,trivial⟩⟩
private def h23 : PLift (statePass 18 v23 = true) :=
  ⟨by decide +kernel⟩
private def h24 : PLift (statePass 19 v24 = true) :=
  ⟨verify [(6121,0)] (by decide +kernel) ⟨h23.down,trivial⟩⟩
private def h25 : PLift (statePass 20 v25 = true) :=
  ⟨verify [(3061,0)] (by decide +kernel) ⟨h24.down,trivial⟩⟩
private def h26 : PLift (statePass 21 v26 = true) :=
  ⟨verify [(1531,0)] (by decide +kernel) ⟨h25.down,trivial⟩⟩
private def h27 : PLift (statePass 22 v27 = true) :=
  ⟨verify [(421,0)] (by decide +kernel) ⟨h26.down,trivial⟩⟩
private def h28 : PLift (statePass 23 v28 = true) :=
  ⟨verify [(383,1)] (by decide +kernel) ⟨h27.down,trivial⟩⟩
private def h29 : PLift (statePass 24 v29 = true) :=
  ⟨verify [(367,0)] (by decide +kernel) ⟨h28.down,trivial⟩⟩
private def h30 : PLift (statePass 25 v30 = true) :=
  ⟨verify [(191,1),(211,0)] (by decide +kernel) ⟨h22.down,h29.down,trivial⟩⟩
private def h31 : PLift (statePass 26 v31 = true) :=
  ⟨verify [(127,0)] (by decide +kernel) ⟨h30.down,trivial⟩⟩
private def h32 : PLift (statePass 27 v32 = true) :=
  ⟨verify [(73,0)] (by decide +kernel) ⟨h31.down,trivial⟩⟩
private def h33 : PLift (statePass 27 v33 = true) :=
  ⟨by decide +kernel⟩
private def h34 : PLift (statePass 28 v34 = true) :=
  ⟨verify [(71,2),(53,3),(73,0)] (by decide +kernel) ⟨h19.down,h32.down,h33.down,trivial⟩⟩
private def h35 : PLift (statePass 29 v35 = true) :=
  ⟨verify [(37,0)] (by decide +kernel) ⟨h34.down,trivial⟩⟩
private def h36 : PLift (statePass 30 v36 = true) :=
  ⟨verify [(23,1)] (by decide +kernel) ⟨h35.down,trivial⟩⟩
private def h37 : PLift (statePass 31 v37 = true) :=
  ⟨verify [(19,0)] (by decide +kernel) ⟨h36.down,trivial⟩⟩
private def h38 : PLift (statePass 32 v38 = true) :=
  ⟨verify [(5,1)] (by decide +kernel) ⟨h37.down,trivial⟩⟩
theorem checked : statePass 32 (262144,374706,5,6,[]) = true := h38.down
end OMA.SupportGap.LinearCertificate.Generated

private theorem bk3257 : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 6 * 257 → c ∈ ({3, 257} : Finset ℕ) := by
  intro c hc hd
  rcases hc.dvd_mul.mp hd with h | h
  · exact Finset.mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp
      (hc.dvd_of_dvd_pow h)))
  · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp h)))

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R2_H2_R2.H2 := by
  refine ⟨261, ?_⟩
  intro a R _mod8 ha _dloop _kloop hR no257 E hbudget h5 h19 h23 hno31 h37 hno47 h73
  have hp3 : ∀ p ∈ R, p.Prime ∧ 3 < p := by
    intro p hp
    have h := hR p hp
    have hne3 : p ≠ 3 := by intro he; subst p; exact h.2.2 (Finset.mem_insert_self 3 _)
    have h2le := h.1.two_le
    exact ⟨h.1, by omega⟩
  obtain ⟨S1, _, S3, _, _, S6, _, _⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts
    (fun p hp => ⟨(hR p hp).1, (hR p hp).2.1⟩) bk3257 E
  have hledger : ∀ r, 3 < r → (∑ p ∈ R, (p + 1).factorization r) ≤ if r ∈ R then 1 else 0 := by
    intro r hr3
    by_cases hrp : r.Prime
    · have hr2 : r ≠ 2 := by omega
      by_cases hr257 : r = 257
      · subst r
        have hsum0 : ∑ p ∈ R, (p + 1).factorization 257 = 0 := by
          apply Finset.sum_eq_zero
          intro p hp
          exact Nat.factorization_eq_zero_of_not_dvd (no257 p hp)
        rw [hsum0]
        split_ifs <;> omega
      · have hrN : r ∉ ({3, 257} : Finset ℕ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          omega
        by_cases hex : ∃ p₀ ∈ R, r ∣ p₀ + 1
        · obtain ⟨p₀, hp₀R, hd₀⟩ := hex
          have hrR : r ∈ R := S1 r hrp hr2 hrN p₀ hp₀R hd₀
          rw [if_pos hrR]
          have hnsq : ¬ r * r ∣ p₀ + 1 := S6 r hrp hr2 hrN p₀ hp₀R
          have hp₀le : (p₀ + 1).factorization r ≤ 1 := by
            by_contra hgt
            have h2le : 2 ≤ (p₀ + 1).factorization r := by omega
            have hd2 : r ^ 2 ∣ p₀ + 1 := (hrp.pow_dvd_iff_le_factorization (by omega)).mpr h2le
            rw [sq] at hd2
            exact hnsq hd2
          have herase0 : ∑ p ∈ R.erase p₀, (p + 1).factorization r = 0 := by
            apply Finset.sum_eq_zero
            intro p hp
            have hpR : p ∈ R := Finset.mem_of_mem_erase hp
            have hpne : p ≠ p₀ := Finset.ne_of_mem_erase hp
            apply Nat.factorization_eq_zero_of_not_dvd
            intro hdp
            exact hpne (S3 r hrp hr2 hrN p hpR p₀ hp₀R hdp hd₀)
          rw [← Finset.add_sum_erase R (fun p => (p + 1).factorization r) hp₀R, herase0, add_zero]
          exact hp₀le
        · push Not at hex
          have hsum0 : ∑ p ∈ R, (p + 1).factorization r = 0 := by
            apply Finset.sum_eq_zero
            intro p hp
            exact Nat.factorization_eq_zero_of_not_dvd (hex p hp)
          rw [hsum0]
          split_ifs <;> omega
    · have hsum0 : ∑ p ∈ R, (p + 1).factorization r = 0 := by
        apply Finset.sum_eq_zero
        intro p hp
        exact Nat.factorization_eq_zero_of_not_prime (p + 1) hrp
      rw [hsum0]
      split_ifs <;> omega
  have hnoban : ∀ p ∈ R, OMA.SupportGap.isBanned p = false := by
    intro p hp
    have hnot := (hR p hp).2.2
    have hm13 : 13 ∉ R := by
      intro h13
      have h7 : 7 ∈ R := S1 7 (by norm_num) (by decide) (by decide) 13 h13 (by decide)
      exact (hR 7 h7).2.2 (by decide)
    have hm29 : 29 ∉ R := by
      intro h29
      have heq := S3 5 (by norm_num) (by decide) (by decide) 29 h29 19 h19 (by decide) (by decide)
      omega
    have hm41 : 41 ∉ R := by
      intro h41
      have h7 : 7 ∈ R := S1 7 (by norm_num) (by decide) (by decide) 41 h41 (by decide)
      exact (hR 7 h7).2.2 (by decide)
    by_contra ht
    have htrue : OMA.SupportGap.isBanned p = true := by
      cases hh : OMA.SupportGap.isBanned p
      · exact absurd hh ht
      · rfl
    simp only [OMA.SupportGap.isBanned, Bool.or_eq_true, beq_iff_eq] at htrue
    rcases htrue with (((((((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl
    · exact hnot (by decide)
    · exact hnot (by decide)
    · exact hnot (by decide)
    · exact hm13 hp
    · exact hnot (by decide)
    · exact hm29 hp
    · exact hno31 hp
    · exact hm41 hp
    · exact hnot (by decide)
    · exact hno47 hp
    · exact hnot (by decide)
    · exact hnot (by decide)
    · exact hnot (by decide)
    · exact hnot (by decide)
    · exact hnot (by decide)
  let S := 262144 * ∏ p ∈ R, (p + 1)
  let K := 374706 * ∏ p ∈ R, p
  have hSpos : 0 < S := by
    apply Nat.mul_pos (by decide)
    exact Finset.prod_pos fun p _ => by omega
  have hEK : (2 ^ a + 1) * S = 2 ^ a * K := by
    dsimp [S, K]
    calc (2 ^ a + 1) * (262144 * ∏ p ∈ R, (p + 1))
        = (2 ^ a + 1) * 2 ^ 18 * ∏ p ∈ R, (p + 1) := by ring
      _ = 2 ^ (a + 1) * (3 ^ 6 * 257) * ∏ p ∈ R, p := E
      _ = 2 ^ a * (374706 * ∏ p ∈ R, p) := by rw [pow_succ]; ring
  have hSK : S < K := by
    have h1 : 2 ^ a * S < (2 ^ a + 1) * S := by
      rw [add_mul, one_mul]
      exact Nat.lt_add_of_pos_right hSpos
    rw [hEK] at h1
    exact Nat.lt_of_mul_lt_mul_left h1
  have hgap := OMA.SupportGap.linear_replay_implies_gap OMA.SupportGap.LinearCertificate.Generated.checked
    R ⟨hp3, hbudget, hledger⟩ hnoban h5 h19 h23 h37 h73 hSK
  have hpow : (2 ^ 30 + 1) * (2 ^ a * S) < 2 ^ 30 * (2 ^ a * K) := by
    have h2pos : 0 < 2 ^ a := Nat.pow_pos (by decide)
    calc (2 ^ 30 + 1) * (2 ^ a * S)
        = 2 ^ a * ((2 ^ 30 + 1) * S) := by ring
      _ < 2 ^ a * (2 ^ 30 * K) := Nat.mul_lt_mul_of_pos_left hgap h2pos
      _ = 2 ^ 30 * (2 ^ a * K) := by ring
  have hpow' : 2 ^ 30 * (2 ^ a * S) + 2 ^ a * S < 2 ^ 30 * (2 ^ a * S) + 2 ^ 30 * S := by
    calc 2 ^ 30 * (2 ^ a * S) + 2 ^ a * S
        = (2 ^ 30 + 1) * (2 ^ a * S) := by ring
      _ < 2 ^ 30 * (2 ^ a * K) := hpow
      _ = 2 ^ 30 * ((2 ^ a + 1) * S) := by rw [hEK]
      _ = 2 ^ 30 * (2 ^ a * S) + 2 ^ 30 * S := by ring
  have h2lt : 2 ^ a * S < 2 ^ 30 * S := Nat.lt_of_add_lt_add_left hpow'
  have ha_lt : 2 ^ a < 2 ^ 30 := Nat.lt_of_mul_lt_mul_right h2lt
  have ha_ge : 2 ^ 30 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) (by omega)
  exact absurd ha_lt (not_lt_of_ge ha_ge)
