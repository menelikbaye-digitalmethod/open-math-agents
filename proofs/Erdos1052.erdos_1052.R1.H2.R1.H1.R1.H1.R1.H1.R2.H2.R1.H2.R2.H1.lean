import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R2


/-!
Adapted from npnelson, upstream PR 57666. The verifier specializes to the absent primes 11 and 23; x1 generated the branch certificates for this case.
-- uses note #326226

The finite-support abundance gap of @Dolcruz (#50168), for the exponent-five core.
The original exact enumeration and mathematical approach are in desk notes
#237767 and #238343–238345. Here each remaining chain is charged to a distinct
unspent prefix prime or a ternary valuation. A geometric estimate controls the
Mersenne chains, so one explicit rational bound certifies each discarded prefix.
The remaining prefixes are checked by the Lean kernel using modular divisibility
tests and a decomposed Boolean replay.
-/

/-! Accounting for unused predecessor labels in the prefix search for OMA #50168. -/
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

/-- Each non-Mersenne leaf either consumes one of the remaining ternary valuations
or uses an ordinary prefix prime that no other successor, even in the prefix, uses. -/
theorem resource_bound {P X : Finset ℕ} (hX : X⊆P)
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

end OMA.SupportGap


/-! A product bound for prime successor sets with no repeated supplier. -/

namespace OMA.SupportGap
open Finset
open scoped Classical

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

/-- Each ordinary prime is available for at most one successor in the original valuation ledger. -/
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

/-- The original ledger therefore supplies the tail bound for every subset of the support. -/
theorem ledger_tail {P T : Finset ℕ} (hTP : T ⊆ P) (hpr : ∀ p∈P, p.Prime ∧ 3<p)
    (hv : ∀ r, 3<r → (∑ p∈P, (p+1).factorization r) ≤ if r ∈ P then 1 else 0) :
    (∏ p ∈ T, ((p:ℚ)+1)/p) ≤
      ∏ p ∈ T.filter (fun p => ∀ r ∈ T, ¬ r ∣ p+1), ((p:ℚ)+1)/(p-1) :=
  tail_bound T (fun p hp => hpr p (hTP hp)) (fun r hr p hp q hq =>
    ledger_unique hpr hv r (hTP hr) p (hTP hp) q (hTP hq))

end OMA.SupportGap


/-! A uniform weight bound for a finite family of Mersenne numbers above a cutoff. -/

namespace OMA.SupportGap
open Finset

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

end OMA.SupportGap

namespace OMA.SupportGap
open Finset
open scoped Classical

def abundance (X : Finset ℕ) : ℚ := ∏ p∈X, ((p:ℚ)+1)/p
def ternary (X : Finset ℕ) := ∑ p∈X,cost p 3
def tailCap (m c : ℕ) : ℚ := (((m:ℚ)+1)/(m-1))^c * (((m:ℚ)+1)/(m-3))

/-- A single rational expression bounds all completions, regardless of their length. -/
theorem coarse_tail {P X : Finset ℕ} (hX : X⊆P) (hp : ∀ p∈P, p.Prime ∧ 3<p)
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

end OMA.SupportGap

namespace OMA.SupportGap
open Finset
open scoped Classical

def D : ℕ := 2^128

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

/-- Any completion below the target enforces a lower bound on the next prime. -/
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

/-- The cross-multiplied bound uses only natural-number arithmetic. -/
theorem coarse_cut {P X : Finset ℕ} (hX : X⊆P) (hpr : ∀ p∈P,p.Prime ∧ 3<p)
    (budget : ternary P ≤ 4)
    (labels : ∀ r, 3<r → (∑ p∈P,cost p r) ≤ if r∈P then 1 else 0)
    {s t m c : ℕ} (cm : c = (free X).card+(4-ternary X)) (hm : 5 ≤ m)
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

/-- One replay step, expressed independently of the data structure for its certificate. -/
theorem complete_step {P X : Finset ℕ} (hX : X⊆P) (hpr : ∀ p∈P,p.Prime ∧ 3<p)
    (budget : ternary P ≤ 4)
    (labels : ∀ r, 3<r → (∑ p∈P,cost p r) ≤ if r∈P then 1 else 0)
    {s t B minP c : ℕ} (hs : 0<s) (cm : c = (free X).card+(4-ternary X))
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

end OMA.SupportGap

namespace OMA.SupportGap
open Finset
open scoped Classical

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
    4-ternary X-j = 4-ternary (insert p X) := by
  simp only [ternary, sum_insert pX,hj]
  omega

theorem init_lower {P : Finset ℕ} (hpr : ∀ p∈P,p.Prime ∧ 3<p) : ∀ p∈P,5≤p := by
  intro p hp
  obtain ⟨pr,gt⟩ := hpr p hp
  have ne : p≠4 := by rintro rfl; exact absurd pr (by decide)
  omega

theorem original_gap {P : Finset ℕ} (hp : ∀ p∈P,p.Prime ∧ 3<p)
    (pass : (128:ℚ)*abundance P < 243 → strictGap 128 243 P) :
    let S := 128*∏ p∈P,(p+1)
    let K := 243*∏ p∈P,p
    S<K → (2^128+1)*S < 2^128*K := by
  intro S K less
  have pos : 0 < ∏ p∈P,(p:ℚ) := prod_pos fun p h => by exact_mod_cast (hp p h).1.pos
  have aeq : abundance P = (∏ p∈P,((p:ℚ)+1))/(∏ p∈P,(p:ℚ)) := by
    rw [abundance,prod_div_distrib]
  have ss : (S:ℚ) = 128*∏ p∈P,((p:ℚ)+1) := by simp [S]
  have kk : (K:ℚ) = 243*∏ p∈P,(p:ℚ) := by simp [K]
  have lessR : (S:ℚ)<K := by exact_mod_cast less
  rw [ss,kk] at lessR
  have gap := pass (by rwa [aeq,← mul_div_assoc,div_lt_iff₀ pos])
  unfold strictGap at gap
  rw [aeq,← mul_div_assoc,div_lt_iff₀ pos] at gap
  have goalR : (((D+1:ℕ):ℚ))*S < (D:ℚ)*K := by
    rw [ss,kk]
    simpa only [mul_assoc, Nat.cast_ofNat] using gap
  exact_mod_cast goalR

end OMA.SupportGap

namespace OMA.SupportGap
open Finset
open scoped Classical

/-- The least unexamined prime uses only as-yet unused primes from the examined prefix. -/
theorem nextfactor {P X : Finset ℕ} {p : ℕ} (hx : X ⊆ P)
    (hpr : ∀ q ∈ P, q.Prime ∧ 3<q) (budget : (∑ q∈P,cost q 3) ≤ 4)
    (labels : ∀ r, 3<r → (∑ q∈P,cost q r) ≤ if r∈P then 1 else 0)
    (hp : p ∈ P \ X) (hmin : ∀ q ∈ P \ X, p ≤ q) :
    ∃ U ⊆ free X, ∃ i j : ℕ, U = (free X).filter (fun r => r ∣ p+1) ∧ j=cost p 3 ∧
      0 < i ∧ j+(∑ q∈X,cost q 3) ≤ 4 ∧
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

/-- The inserted prime becomes a free label and the labels supplied to it are spent. -/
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

end OMA.SupportGap


/-! Numerical forest replay for the odd exponent-five branch of Erdős 1052.
The search is based on the algorithm contributed by @Dolcruz. -/
namespace OMA.SupportGap

def capOK (m s t c : ℕ) : Bool :=
  decide ((2^128+1)*s*(m+1)^(c+1) < 2^128*t*(m-1)^c*(m-3))

def capCeiling (s t c : ℕ) : ℕ → ℕ → ℕ
  | 0, m => m
  | n+1, m => if capOK m s t c then m else capCeiling s t c n (2*m)

/-- Enumerate odd products of a subset, discarding those above the ceiling. -/
def supportProducts (B : ℕ) : List ℕ → ℕ → List ℕ
  | [], u => [u]
  | r :: rs, u =>
    supportProducts B rs u ++
      (if 2*(u*r) ≤ B+1 then supportProducts B rs (u*r) else [])

/-- Repeated squaring with a fixed number of binary digits. -/
def fermatAux (p : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, v => v
  | k+1, a, e, v => fermatAux p k (a*a%p) (e/2) (if e%2=0 then v else v*a%p)

/-- A prime has no nontrivial common divisor with any of the fixed integers. -/
def coprimeOrDivides (p v : ℕ) : Bool :=
  let g := p.gcd v
  g == 1 || g == p

def possiblePrime (p : ℕ) : Bool :=
  let g := p.gcd 301885879036580993591969405800184654295847669019550178277685145281712104931658547038172977798214778754137435391861821189011153134792730731026192638745086689990850574330734542560727918868864693691274781772270682172501824404487609795813452557403980466442433083317733050113496439888234684042261354333005537470551856134517888806158353623308355158998132388994007488604559738947106418496227665151076893278411521377890079117161074450415076563181817700705629323260606250618187547182385811631342510063226214562541214935094055901333939875479132721166133285643996687033185075717773495416896279807774283472596581427662586539397253925640332125820631752914819476960444517917713656536453854426968320139296540774355560687044184119575905582216094013525162161964130872857042011458463015574985070019701925397342051888271841319176383661828019267351805600450150369669782990384346902020601501413497775877504979072926233029024137706846910174547700250433351479904665987006362986232660622895869106079270328914181853361093760677280311700158187343983579071869694577948650196951844389151266373138084920713666618154581587586443271713807977154712219826797152831065531184439861425306869357383345409681515955101064263532752871196438481347035070329997928360771798250123669267245864801080029219307310359745269616259886351734732069710128050263365235780898186283302733796889101445915387692478681939190370426522880910271127604886669022424518124928396946461269258849027246393414568767201401384277014822822687308725415337578475449596815854156267628257384013806162837447977464280755958165728565031128361794041329468119790460259251616250564691385081572585771467571408857121335620203979826303156135069832570067671232263189156213946971383928747938480203883926125082906478187242151946678974833059877868923437803561669510417813590793519740912917206533314752560148913981996405818235310648992566715606296737609414155461387045065777124240246624593243752113748354846195987696078765012623179722279135844792502988842278438758521341363311213459914375992365296827034705195364095168582291023335026838650989390816499604419052224800907575390852880648422833103856576356003707403311326665546914275254591061812318095650018366985725768953976920349462450835586497822458783610021193610540417371869068338542906911951415291744155983909288356136016441397384709884279457123766877999692697932117459275767081588562837589520742951873678539643804146821166370057190883220695850671431208378438797480689220552138940776826100504531318099485927685257608431283018952714144110854932815023772176942042442938111461191417241429300533544587724502602853133078838403490765218786742863251760649216610221337602007955621429134402404097731470895528194228895317901899120601388579499429269941388821199242144152080549531402308142712071338067271007314578213704219565240092606136782986974081930196708041612990924062013563940866364018251061067087681680805977027674070039693664058959784161675323374774469003522716511983965453716096606034170219765584360610849386525948674251106139604203963997536558066675493227590094410029699957495641553499693545017111866118641527513036777515016383974221182121448051678204143009011728472351823765739252228346856822614213362708204882339222000476945055
  g == 1 || (g == p && ([1246493179049640193009455302531694877002234378393171879356372899295259646001383779010773225176760193520186515767104491536187474693262120851838115988726119579871652749815855364767619401630933324872990476795834641548344807584292111525323651853045524230639340508240932152321379288805612845844864101103056575860662791568317648277331638867267268709088826318108345772654451392563584808927825267516495568695315720197332039871332340464731426936010679115647635,3152282691268621198963526090759539864471990437817047289705772654872587638894228624145558500284888149820374061962629600732127301508999543,1618470090055063675898499088035648211405638463,22587872778997] : List ℕ).all (coprimeOrDivides p))

/-- The interval of binary exponents is trimmed using floor logarithms. -/
def powersFor (low B u : ℕ) : List ℕ :=
  let start := max 1 (low.log2 - u.log2)
  let stop := ((B+1)/u).log2 + 1
  (List.range (stop-start)).map (fun k => 2^(start+k)*u-1)

def options (low B budget : ℕ) (labels : List ℕ) : List (ℕ × ℕ) :=
  (supportProducts B labels 1).flatMap fun v =>
    (List.range (budget+1)).flatMap fun j =>
      ((powersFor low B (v*3^j)).filter fun p =>
        low ≤ p && p ≤ B && p != 11 && p != 23 && possiblePrime p).map fun p => (p,j)

def replay : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _, _ => false
  | fuel+1, s, t, minP, budget, labels =>
    if t ≤ s then true else
    if (2^128+1)*s ≥ 2^128*t then false else
    let low := max minP (s/(t-s)+1)
    let c := labels.length + budget
    if capOK low s t c then true else
    let B := capCeiling s t c 128 low
    capOK B s t c && (options low B budget labels).all fun pj =>
      replay fuel (s*(pj.1+1)) (t*pj.1) (pj.1+1) (budget-pj.2)
        (pj.1 :: labels.filter (fun r => (pj.1+1)%r != 0))

end OMA.SupportGap


namespace OMA.SupportGap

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
    (h31 : p ≠ 11) (h61 : p ≠ 23) (pass : possiblePrime p = true) :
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
    by simp [hlo,hhi,h31,h61,pass]⟩,rfl⟩

theorem le_capCeiling (s t c n m : ℕ) : m ≤ capCeiling s t c n m := by
  induction n generalizing m with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    simp only [capCeiling]
    split
    · exact le_rfl
    · exact (show m ≤ 2*m by omega).trans (ih _)

/-- The one-step interface used to induct over a genuine finite support. -/
theorem replay_cases {fuel s t minP budget : ℕ} {labels : List ℕ}
    (h : replay (fuel+1) s t minP budget labels = true) :
    t ≤ s ∨ ((2^128+1)*s < 2^128*t ∧
      let lo := max minP (s/(t-s)+1)
      capOK lo s t (labels.length+budget) = true ∨
        ∃ B ≥ lo, capOK B s t (labels.length+budget) = true ∧
          ∀ p j, (p,j) ∈ options lo B budget labels →
            replay fuel (s*(p+1)) (t*p) (p+1) (budget-j)
              (p :: labels.filter (fun r => (p+1)%r != 0)) = true) := by
  by_cases hi : t ≤ s
  · exact Or.inl hi
  apply Or.inr
  by_cases hg : (2^128+1)*s ≥ 2^128*t
  · simp only [replay, if_neg hi, if_pos hg, Bool.false_eq_true] at h
  refine ⟨Nat.lt_of_not_ge hg, ?_⟩
  let lo := max minP (s/(t-s)+1)
  let c := labels.length+budget
  by_cases hl : capOK lo s t c = true
  · exact Or.inl hl
  refine Or.inr ⟨capCeiling s t c 128 lo, le_capCeiling s t c 128 lo, ?_⟩
  simp only [replay, if_neg hi, if_neg hg] at h
  change (if capOK lo s t c then true else _) = true at h
  rw [if_neg hl] at h
  obtain ⟨hb, all⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨hb, fun p j mem => List.all_eq_true.mp all (p,j) mem⟩

end OMA.SupportGap

namespace OMA.SupportGap

theorem possiblePrime_of_prime {p : ℕ} (hp : p.Prime) (_h : 3 < p) : possiblePrime p = true := by
  have gcd_options (v : ℕ) : p.gcd v=1 ∨ p.gcd v=p :=
    (Nat.dvd_prime hp).mp (Nat.gcd_dvd_left p v)
  simp only [possiblePrime,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.all_eq_true]
  rcases gcd_options _ with h | h
  · exact Or.inl h
  · right
    refine ⟨h,?_⟩
    intro v _
    simpa only [coprimeOrDivides,Bool.or_eq_true,beq_iff_eq] using gcd_options v

end OMA.SupportGap


/-! The terminal cutoff can be checked by linear arithmetic, independently of forest depth. -/
namespace OMA.SupportGap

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
  have cpos : 0 ≤ (c:ℚ) := by positivity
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

end OMA.SupportGap


namespace OMA.SupportGap

def exactCut (s t c : ℕ) : ℕ :=
  (2^128*t*(2*c+3)+(2^128+1)*s)/(2^128*t-(2^128+1)*s)+1

theorem exactCut_cap {s t c m : ℕ} (hm : 5 ≤ m)
    (gap : (2^128+1)*s < 2^128*t) (hc : exactCut s t c ≤ m) : capOK m s t c = true := by
  let L := (2^128+1)*s
  let R := 2^128*t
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
    if t ≤ s then true else if 2^128*t ≤ (2^128+1)*s then false else
    let lo := max minP (s/(t-s)+1)
    let B := exactCut s t (ls.length+b)
    if B ≤ lo then true else
    (options lo (B-1) b ls).all fun pj =>
      linearReplay f (s*(pj.1+1)) (t*pj.1) (pj.1+1) (b-pj.2)
        (pj.1 :: ls.filter (fun r => (pj.1+1)%r != 0))

end OMA.SupportGap

namespace OMA.SupportGap
open Finset
open scoped Classical

theorem linear_replay_sound
    (opt : ∀ {low B b : ℕ} {ls : List ℕ} {U : Finset ℕ} {p i j : ℕ},
      ls.Nodup → (∀ r ∈ ls,0 < r) → U ⊆ ls.toFinset → 0 < i → j ≤ b →
      p+1 = 2^i*3^j*(∏ r ∈ U,r) → p.Prime → 3 < p → p ≠ 11 → p ≠ 23 →
      low ≤ p → p ≤ B → (p,j)∈options low B b ls)
    {P : Finset ℕ} (hp : ∀ p ∈ P,p.Prime ∧ 3 < p) (tern : ternary P ≤ 4)
    (labels : ∀ r, 3 < r → (∑ p ∈ P,cost p r) ≤ if r ∈ P then 1 else 0)
    (no31 : 11 ∉ P) (no61 : 23 ∉ P)
    (fuel : ℕ) (s t minP b : ℕ) (ls : List ℕ) (X : Finset ℕ)
    (hx : X ⊆ P) (hpref : ∀ r ∈ X,r < minP) (hres : ∀ r ∈ P\X,minP ≤ r)
    (min5 : 5≤ minP) (hs : 0 < s) (hb : b=4-ternary X)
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
      have cval : c=(free X).card+(4-ternary X) := by
        rw [←hls,List.toFinset_card_of_nodup nodup,←hb]
      have close (B : ℕ) (B5 : 5 ≤ B) (cap : capOK B s t c = true)
          (rec : ∀ p ∈ P\X, (∀ q ∈ P\X,p ≤ q) → lo ≤ p → p < B →
            ((s*(p+1):ℕ):ℚ)*abundance (P\insert p X) < (t*p:ℕ) →
            strictGap (s*(p+1)) (t*p) (P\insert p X)) : strictGap s t (P\X) :=
        complete_step hx hp tern labels hs cval (lt_of_not_ge small) B5
          (of_decide_eq_true cap) hres rec sub
      let B := exactCut s t c
      by_cases done : B ≤ lo
      · exact close lo lo5 (exactCut_cap lo5 (lt_of_not_ge small) done)
          (fun _ _ _ h₁ h₂ => False.elim (not_lt_of_ge h₁ h₂))
      · have B5 : 5 ≤ B := lo5.trans (le_of_not_ge done)
        have hr : ∀ pj∈options lo (B-1) b ls,
            linearReplay fuel (s*(pj.1+1)) (t*pj.1) (pj.1+1) (b-pj.2)
              (pj.1::ls.filter (fun r => (pj.1+1)%r != 0)) = true := by
          change (if B ≤ lo then true else _) = true at run
          simpa only [if_neg done,List.all_eq_true] using run
        apply close B B5 (exactCut_cap B5 (lt_of_not_ge small) (le_refl B))
        intro p pm least lop pB tailSub
        obtain ⟨pP,pX⟩ := mem_sdiff.mp pm
        have pp := hp p pP
        obtain ⟨U,Usub,i,j,Uid,jid,ipos,jcap,fact⟩ := nextfactor hx hp tern labels pm least
        have poss : ∀ r ∈ ls,0 < r := by
          intro r hm
          have hm' : r ∈ free X := hls ▸ List.mem_toFinset.mpr hm
          exact (hp r (hx (mem_filter.mp hm').1)).1.pos
        have jb : j ≤ b := by change j+ternary X ≤ 4 at jcap; omega
        have op : (p,j) ∈ options lo (B-1) b ls := opt nodup poss (hls ▸ Usub) ipos jb
          fact pp.1 pp.2 (fun h => no31 (h ▸ pP)) (fun h => no61 (h ▸ pP)) lop (by omega)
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
          (hr (p,j) op) tailSub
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

end OMA.SupportGap


namespace OMA.SupportGap
open Finset
open scoped Classical

theorem linear_replay_implies_gap (checked : linearReplay 100 128 243 5 4 [] = true) :
    ∀ P : Finset ℕ,
    ((∀ p ∈ P, p.Prime ∧ 3<p) ∧
     (∑ p ∈ P,(p+1).factorization 3) ≤ 4 ∧
     ∀ r, 3<r → (∑ p ∈ P,(p+1).factorization r) ≤ if r ∈ P then 1 else 0) →
    11 ∉ P → 23 ∉ P →
    let S := 128*∏ p ∈ P,(p+1)
    let K := 243*∏ p ∈ P,p
    S<K → (2^128+1)*S < 2^128*K := by
  classical
  intro P cond no31 no61
  obtain ⟨hp,budget,ledger⟩ := cond
  apply original_gap hp
  intro sub
  have opt {low B b : ℕ} {ls : List ℕ} {U : Finset ℕ} {p i j : ℕ}
      (nd : ls.Nodup) (pos : ∀ r∈ls,0<r) (us : U⊆ls.toFinset) (ipos : 0 < i) (jb : j ≤ b)
      (f : p+1=2^i*3^j*(∏ r∈U,r)) (pp : p.Prime) (p3 : 3<p) (n31 : p≠11) (n61 : p≠23)
      (lo : low ≤ p) (hi : p ≤ B) : (p,j)∈options low B b ls := by
    let test := fun r => decide (r∈U)
    have eqset : (ls.filter test).toFinset = U := by
      ext r
      simp only [List.mem_toFinset,List.mem_filter,test,decide_eq_true_eq]
      exact ⟨And.right,fun hu => ⟨List.mem_toFinset.mp (us hu),hu⟩⟩
    have hmap := List.prod_toFinset (fun x : ℕ => x) (nd.filter test)
    rw [eqset] at hmap
    have eqprod : (∏ r∈U,r)=(ls.filter test).prod := by simpa using hmap
    apply mem_options test pos lo hi ipos jb _ n31 n61 (possiblePrime_of_prime pp p3)
    rw [←eqprod,f]
    ring
  have raw := linear_replay_sound @opt hp budget ledger no31 no61 100 128 243 5 4 [] ∅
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
  if t ≤ s then some [] else if 2^128*t ≤ (2^128+1)*s then none else
  let lo := max minP (s/(t-s)+1)
  let B := exactCut s t (ls.length+b)
  if B ≤ lo then some [] else some (options lo (B-1) b ls)

/-- The successor keys are exactly the recursive tests required by the verifier. -/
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
      split
      · rfl
      · rename_i more
        rw [if_neg more] at eq
        obtain rfl := Option.some.inj eq
        exact List.all_eq_true.mpr (fun k hk => sub k hk)

/-- Evaluate all children except the designated keys, whose proofs may be
compiled separately. A missing or invalid branch remains a failed check. -/
def unmaskedPass (fuel : Nat) (st : BranchState) (heavy : List (Nat × Nat)) : Bool :=
  match nextKeys st with
  | none => false
  | some ks => ks.all fun k => heavy.contains k || statePass fuel (childState st k)

theorem composeMasked {fuel : Nat} {st : BranchState} {heavy : List (Nat × Nat)}
    (light : unmaskedPass fuel st heavy = true)
    (checked : ∀ k ∈ heavy, statePass fuel (childState st k) = true) :
    statePass (fuel+1) st = true := by
  cases eq : nextKeys st with
  | none => simp [unmaskedPass,eq] at light
  | some ks =>
    apply composeKeys eq
    intro k hk
    have good := List.all_eq_true.mp (by simpa [unmaskedPass,eq] using light :
      ks.all (fun k => heavy.contains k || statePass fuel (childState st k)) = true) k hk
    by_cases h : k ∈ heavy
    · exact checked k h
    · simpa [h] using good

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

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b4 : statePass 96 (2211840,2747115,20,1,[19,17,7]) = true :=
  verify [] (by decide +kernel) trivial

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b3 : statePass 97 (110592,144585,18,1,[17,7,5]) = true :=
  verify [(19,0)] (by decide +kernel) ⟨b4,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b17 : statePass 85 (131839914077641588727737221120,131889131647886728759550908365,8192,0,[8191,2143,127,103,73,61,47]) = true :=
  verify [] (by decide +kernel) trivial

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b22 : statePass 81 (34508184111883783737245553016934038069397422080,34508748741290123648903958165145836035967955935,131072,0,[131071,31223,16381,2143,127,103,73,47]) = true :=
  verify [] (by decide +kernel) trivial

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b33 : statePass 71 (11571677620600485338226485560584130030064648463387709716465862328389510341191314974679084917423678290361033489236538997221579816960,11571677620648216515275066846443263038630172608969906944076640487315770743781249122330360459338200473074238404185982162301764264845,155539472384,0,[155539472383,100913250271,2147483647,2147477503,536866807,31223,2143,103]) = true :=
  verify [] (by decide +kernel) trivial

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b36 : statePass 69 (23507768874076410814034141854516032538821697062173831457602565731783906295034507960644732032272725089859800662058274417076471697473637230906302518714695680,23507768874078105762491916857590999942234107486071488864757691152922910132678824601512680228463787020789968891396675167946619788809381070794430715596063355,3229224008672,0,[3229224008671,884756497927,2147483647,2147477503,74167,31223,2143]) = true :=
  verify [] (by decide +kernel) trivial

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b35 : statePass 70 (7279695930337098852898040087087247246893089156130687216383021491017762758151329645127250803824450121482489046458879720386404523898849135165440,7279695930339878048260149900139240931606710890328357133082284304825686581524012039151812273468307803220300582949169463993322038521727100620005,884756497928,0,[884756497927,100913250271,2147483647,2147477503,74167,31223,2143]) = true :=
  verify [(3229224008671,0)] (by decide +kernel) ⟨b36,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b37 : statePass 70 (10713029619117599562581258976463872987244184621995253229884539768505969002498232082307470778931429632219715357488353546139744974475132623912960,10713029619125570054736469249290035761704473253560350779749381151653792679175944548319191248358292211701003529122941686529917646599688511071565,1302035505152,0,[1302035505151,110594562241,100913250271,2147483647,2147477503,31223]) = true :=
  verify [] (by decide +kernel) trivial

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b34 : statePass 71 (8227908975390772771839168483461838759733349307180209448430630877722887525317025190076735234681458150058767958619854084877299220480,8227908975403213600884550376033308442632248863845599357375969289478032564453579651874931567956879597488022962862483707107267099315,110594562242,0,[110594562241,100913250271,2147483647,2147477503,74167,31223,2143]) = true :=
  verify [(884756497927,0),(1302035505151,0)] (by decide +kernel) ⟨b35,b37,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b32 : statePass 72 (74397048178432924330026288232828997572129558185011450813086630615309303511796300981073828903645294561378222871087677440,74397048179218115531693000718202539375719367416069081317970414240142862834242697293040877727189046286339673806517017715,100913250272,0,[100913250271,2147483647,2147477503,536866807,74167,31223,2143,103]) = true :=
  verify [(155539472383,0),(110594562241,0)] (by decide +kernel) ⟨b33,b34,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b31 : statePass 73 (737237656877608060976302870507833379600784623759496727639864147644300974872441783569250457921127007670763520,737237656892694571959309324763890890093272550441019590078152327161830405555134309791820992521849780013213165,3153539072,0,[3153539071,2147483647,2147477503,536866807,74167,31223,2143,103]) = true :=
  verify [(100913250271,0)] (by decide +kernel) ⟨b32,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b30 : statePass 74 (233781044104852638710639977289564205406104644502561193457717890499725184591732809698718855106396160,233781044183769547454993090448344373816471592541438846843496846328380373998903376768031485258820115,2147483648,0,[2147483647,2147477503,536866807,74167,31223,16381,2143,103,47]) = true :=
  verify [(3153539071,0)] (by decide +kernel) ⟨b31,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b29 : statePass 75 (108862781946013047690801311884803793116521390388981063597704232903069436825687442765905920,108862782033454780228644549230574128705563825204504035435617380665614155430587722081048045,2147477504,0,[2147477503,536866807,74167,31223,16381,2143,103,47]) = true :=
  verify [(2147483647,0)] (by decide +kernel) ⟨b30,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b39 : statePass 74 (179614382754227601276316671994552804463787343911834773284414316535090846575452777760373141971927040,179614382765318929368841700094441605198007221744696145882061451061484179116076986824994307637285395,3153539072,0,[3153539071,1123549183,536866807,1048573,74167,31223,103]) = true :=
  verify [] (by decide +kernel) trivial

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b38 : statePass 75 (56956447550946215540124651417210284199639478547052158827482038736918762544969913015992320,56956447572524440547463158446607876258656705174748141207368428086136174310959404893003245,1123549184,0,[1123549183,536866807,1048573,74167,31223,16381,103,47]) = true :=
  verify [(3153539071,0)] (by decide +kernel) ⟨b39,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b28 : statePass 76 (50693328215657549300596217973142406020063896505889108302251269079217063046676480,50693328279981883576754074722697632239439495168720300878335851262984874878378515,536866808,0,[536866807,1048573,74167,31223,16381,2143,103,47]) = true :=
  verify [(2147477503,0),(1123549183,0)] (by decide +kernel) ⟨b29,b38,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b45 : statePass 71 (132772091518898868163676814782112584064491601132214924578090489348460214127053747175228535031948608495152406258712974423983390720,132772091519026192807162086402457001974020464217040297600379689324921736421403278070550690587235324617735659806186809922764731885,32739688448,0,[32739688447,4860608503,3153539071,2147483647,2147477503,67108351,2143,103]) = true :=
  verify [] (by decide +kernel) trivial

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b44 : statePass 72 (4055386529709314971294280740924434348010433490494494658487792624838975808174854479764551455023931707731332112727408640,4055386529837071568000009514643290092699410965077113630738017307465727834187758178655300097188347707361909942923495955,4860608504,0,[4860608503,3153539071,2147483647,2147477503,67108351,31223,2143,103]) = true :=
  verify [(32739688447,0)] (by decide +kernel) ⟨b45,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b43 : statePass 73 (834337208267641003842156126245471085159100789511866981354356085132458511654460636594514639195045877682012160,834337208465577909145177149570420790727775872690381464104108141018434916355113445073792666487533342358124485,3153539072,0,[3153539071,2147483647,2147477503,607576063,67108351,31223,2143,103]) = true :=
  verify [(4860608503,0)] (by decide +kernel) ⟨b44,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b42 : statePass 74 (264571704747738417696749604834282860332703938513899275814761836295541706754049260308170565516001280,264571704894401769454143905728200438943531285866342597188042938637317081889775465247055652061567035,2147483648,0,[2147483647,2147477503,607576063,67108351,31223,16381,2143,103,47]) = true :=
  verify [(3153539071,0)] (by decide +kernel) ⟨b43,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b41 : statePass 75 (123200800618034981981268899903764417549923033692827111023832967642481302262306800255631360,123200800743700270633140660990654071762312835840813551577206929314194252343834246318270405,2147477504,0,[2147477503,607576063,67108351,31223,16381,2143,103,47]) = true :=
  verify [(2147483647,0)] (by decide +kernel) ⟨b42,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b46 : statePass 75 (64458025168928568058475631776141851433546520526615214891631728751747739329087826097602560,64458025207321685952369244624458984595085630985238397596335241726116328271593913195147205,1123549184,0,[1123549183,607576063,67108351,1048573,31223,16381,103,47]) = true :=
  verify [] (by decide +kernel) trivial

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b52 : statePass 70 (2365542526877442424200071821519821342190169541471973890053502997162300499997019591453064977473683765836871453737184235534819944114181182249490186240,2365542526877446296507899221994795382642599206496691437300542986135332116057983229415670032071928021115153605890317712862056946251604651762155922235,413413211766272,0,[413413211766271,14812872433663,2147483647,2147477503,607576063,31223,16381]) = true :=
  verify [] (by decide +kernel) trivial

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b51 : statePass 71 (5721980961302295269468394953623616552222598514799902901314761809017359484135279616949048091341480586570931913698091994843279439953920,5721980961302318476972450549788160319351467968513765578719087722536951166328042483002108489898788808788016226679112416725421954585285,14812872433664,0,[14812872433663,807447679231,2147483647,2147477503,607576063,31223,16381]) = true :=
  verify [(413413211766271,0)] (by decide +kernel) ⟨b52,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b50 : statePass 72 (386284360911555448472086503375219549086185851054960981868753241632436552806661286251652485102474205345969243948350177280,386284360911583092797439401216198808018529039255480424597585150960217697517885466390538139975748620016762611892534267195,807447679232,0,[807447679231,2147483647,2147477503,1808211967,607576063,31223,16381]) = true :=
  verify [(14812872433663,0)] (by decide +kernel) ⟨b51,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b49 : statePass 73 (478401722919023027812645630160620924750867723421568804874785303459255299195818304950781384751361609999319040,478401722919649750832958068077851883072346108342418646757279790953843420246610971202718641572713733459707845,2147483648,0,[2147483647,2147477503,1808211967,607576063,67108351,31223,16381,47]) = true :=
  verify [(807447679231,0)] (by decide +kernel) ⟨b50,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b48 : statePass 74 (222773162144712651061194776632180868066320067002237217908159505324091435966928631510018084548116480,222773162248741329219983609997590767717890849365065570977677294021249150050738882857122237062936635,2147477504,0,[2147477503,1808211967,607576063,67108351,31223,16381,47]) = true :=
  verify [(2147483647,0)] (by decide +kernel) ⟨b49,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b47 : statePass 75 (103737134256244414219109219889728292150863931472521361466219813459844017982750720125829120,103737134352993186732342504077720607310078465285354642887580133136905392787595075847983045,1808211968,0,[1808211967,607576063,67108351,1048573,31223,16381,47]) = true :=
  verify [(2147477503,0)] (by decide +kernel) ⟨b48,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b40 : statePass 76 (57370007550046485600469833794247009513689896931664021298093638908955621945507840,57370007635279181144995986014133379148285697240579451871075982729023379363352635,607576064,0,[607576063,67108351,1048573,31223,16381,2143,103,47]) = true :=
  verify [(2147477503,0),(1123549183,0),(1808211967,0)] (by decide +kernel) ⟨b41,b46,b47,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b53 : statePass 76 (92329855900856062763256138762616280936094677874396784276619450119100454068551680,92329856095567303344571085362959222890922081014231088612655588566834137669001915,977817728,0,[977817727,67108351,1048573,31223,16381,2143,47]) = true :=
  verify [] (by decide +kernel) trivial

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b27 : statePass 77 (94424403707329862159398421913880744179036481811870754174564781585858560,94424404003024689840350056737066317157207849448439267876614788112584645,67108352,0,[67108351,1048573,74167,31223,16381,2143,103,47]) = true :=
  verify [(536866807,0),(607576063,0),(977817727,0)] (by decide +kernel) ⟨b28,b40,b53,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b55 : statePass 76 (96613472061052488499409525704162996871521978620970830749036101217926661705564160,96613472136393729151347733775963379288846634525227273734936961567868325387632995,1123549184,0,[1123549183,61113607,1048573,131071,31223,16381,47]) = true :=
  verify [] (by decide +kernel) trivial

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b54 : statePass 77 (85989535159550690839547194850851315176178329742768813892028158170890240,85989535303141001128161323914169389137321489668358624702001106406276765,61113608,0,[61113607,1048573,131071,31223,16381,2143,47]) = true :=
  verify [(1123549183,0)] (by decide +kernel) ⟨b55,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b56 : statePass 77 (111599615682415512255470152326014860970488509818651893025079380221624320,111599616287827950090444687728166363863475987037075936653478982848300485,79314944,0,[79314943,1048573,131071,74167,31223,16381,2143]) = true :=
  verify [] (by decide +kernel) trivial

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b26 : statePass 78 (1407043995169630482944930936672096256797313124480701808540385280,1407044020542610111822745528899470606232119299853445480676686395,1048574,0,[1048573,131071,74167,31223,16381,2143,103,47]) = true :=
  verify [(67108351,0),(61113607,0),(79314943,0)] (by decide +kernel) ⟨b27,b54,b56,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b25 : statePass 79 (1341864279649915488029391284422555066974112580018865438720,1341865583552704591690559959964132784491036198579827518615,524288,0,[524287,131071,74167,31223,16381,2143,103,47]) = true :=
  verify [(1048573,0)] (by decide +kernel) ⟨b26,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b24 : statePass 80 (2559402999210196472224028176159963735531068000829440,2559410367895264600668259865234371221279635387831145,131072,0,[131071,74167,31223,16381,2143,103,47]) = true :=
  verify [(524287,0)] (by decide +kernel) ⟨b25,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b23 : statePass 81 (19526695245439121034424043092040738949059051520,19526900442472130377186867157757026506852281495,74168,0,[74167,31223,16381,2143,103,47]) = true :=
  verify [(131071,0)] (by decide +kernel) ⟨b24,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b21 : statePass 82 (263276551146574277780498909125778488688640,263282867615949551379816726546267565181985,31224,0,[31223,16381,2143,127,103,73,47]) = true :=
  verify [(131071,0),(74167,0)] (by decide +kernel) ⟨b22,b23,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b65 : statePass 74 (307767670308195862239232020101057540646221395981386827936564173723001032367569312081536488570880,307767670405472315054964278770035113070510989705019427334697302953596188880902663986390423295505,1167020418,0,[1167020417,1073733343,770047,524287,26161,16381,2143]) = true :=
  verify [] (by decide +kernel) trivial

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b69 : statePass 71 (6713777992857514377929334394313489508789094867144975725267213609597884591336728926786826322368106416746431178430800772454154240,6713777992927297450941865694652569048478747711684316368104245400154753291149429139867520983978011596191103877872197134980984785,100931600384,0,[100931600383,54863593471,4091842751,1123549183,1073733343,524287,149503]) = true :=
  verify [] (by decide +kernel) trivial

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b68 : statePass 72 (66518097080741463515139088298412782539844670765593948290516919042593079659700097268466852514741023139293128147599360,66518097082091894594960052795981326240918599937110801693332993350033258544268505774333145143923379853964956404174895,54863593472,0,[54863593471,4091842751,1123549183,1073733343,770047,524287,149503]) = true :=
  verify [(100931600383,0)] (by decide +kernel) ⟨b69,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b67 : statePass 73 (1212426909562338766287421070121128185000063110076734499220607651607255618513272459756732511295118382202880,1212426909609052038737173895096014248477964046284568637225439559105274534347107016794283601400582779809745,4091842752,0,[4091842751,1123549183,1073733343,770047,524287,149503,26161]) = true :=
  verify [(54863593471,0)] (by decide +kernel) ⟨b68,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b66 : statePass 74 (296303397526635638975654622155218193731815994789414258317179743765298930654819176139428661821440,296303397610465026087991496987029316190348402341272825033211927333244320548208431579164465648495,1123549184,0,[1123549183,1073733343,770047,524287,149503,26161,16381,3903]) = true :=
  verify [(4091842751,0)] (by decide +kernel) ⟨b67,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b64 : statePass 75 (263720896019658040155413990452613949592629489008123616168439799930733544687278395228160,263720896328990545034281331489365976594144701844594572619801306315617089054666182405265,1073733344,0,[1073733343,770047,524287,149503,26161,16381,3903,2143]) = true :=
  verify [(1167020417,0),(1123549183,0)] (by decide +kernel) ⟨b65,b66,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b63 : statePass 76 (245611163603444953792376583261452621511053203362308562309526079065989725552640,245611164120280602140415538431655071173611399943826250927742034658615504179855,33554168,0,[33554167,770047,524287,149503,26161,16381,3903,2143]) = true :=
  verify [(1073733343,0)] (by decide +kernel) ⟨b64,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b62 : statePass 77 (7319840670865239567030140138222250705517514347615728761610959302164480,7319840904418238192008031027313390649024647220234263330922267706977065,4194272,0,[4194271,770047,524287,149503,26161,16381,3903,2143]) = true :=
  verify [(33554167,0)] (by decide +kernel) ⟨b63,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b61 : statePass 78 (1745199326811718354706165965922632272183948572628510683525283840,1745199798586748016999385835420122030508912566745034674898753015,770048,0,[770047,524287,149503,131071,26161,16381,3903,2143]) = true :=
  verify [(4194271,0)] (by decide +kernel) ⟨b62,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b60 : statePass 79 (2266351353177617959797526863160000769022124039837140910080,2266354908968865558854700862960471283582576864457669044745,524288,0,[524287,149503,131071,26161,16381,3903,2143,47]) = true :=
  verify [(770047,0)] (by decide +kernel) ⟨b61,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b59 : statePass 80 (4322722154956088943095258451766969240230796889948160,4322737182056517821068805564434119639782365125318135,149504,0,[149503,131071,26161,16381,3903,2143,47]) = true :=
  verify [(524287,0)] (by decide +kernel) ⟨b60,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b58 : statePass 81 (28913755852392504167749748847970417114129367040,28914049765265699156998893429791506791050113545,131072,0,[131071,26161,16381,3903,2143,73,47]) = true :=
  verify [(149503,0)] (by decide +kernel) ⟨b59,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b57 : statePass 82 (220594450778141053525922766479266487992320,220598376187453358538493590724046560955895,26162,0,[26161,16381,3903,2143,73,47]) = true :=
  verify [(131071,0)] (by decide +kernel) ⟨b58,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b72 : statePass 80 (778131956068357719358535795671955113428341797442027520,778132012776058298871392433553707865629216147212997915,9492992,0,[9492991,524287,16381,3903,2143,103,47]) = true :=
  verify [] (by decide +kernel) trivial

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b71 : statePass 81 (81969094261151565213426472462207396090541506560,81969108869486792821292302242118197060253838565,524288,0,[524287,18541,16381,3903,2143,103,47]) = true :=
  verify [(9492991,0)] (by decide +kernel) ⟨b72,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b70 : statePass 82 (156343639871886377741673417019285957509120,156343965937524281207224863943065910579995,18542,0,[18541,16381,3903,2143,103,47]) = true :=
  verify [(524287,0)] (by decide +kernel) ⟨b71,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b20 : statePass 83 (8431864948327385273523536674538127360,8432337303140298862371223987005334695,16382,0,[16381,3903,2143,127,103,73,47]) = true :=
  verify [(31223,0),(26161,0),(18541,0)] (by decide +kernel) ⟨b21,b57,b70,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b79 : statePass 77 (26146183061088937915023913864230542033715460770778832878198964867951493120,26146183518887904536960738159291205081227355907560288299010291617285781735,31972352,0,[31972351,13393927,2096893,131071,2143,73,47]) = true :=
  verify [] (by decide +kernel) trivial

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b78 : statePass 78 (817774778067279439280035258720739157185416348812212278852646338560,817774817963430482073737341345064211300174826291638306454545416985,13393928,0,[13393927,2096893,131071,31223,2143,73,47]) = true :=
  verify [(31972351,0)] (by decide +kernel) ⟨b79,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b80 : statePass 78 (1880238072406658238344647996428786093686154124828078625393486069760,1880238243460651225447586158772291907613038876558861764374478782785,30795488,0,[30795487,2096893,131071,31223,2143,127,47]) = true :=
  verify [] (by decide +kernel) trivial

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b77 : statePass 79 (61055634916603959591244275668850777545273974058410070507520,61055642453735225081765589833740635685126163991459585113055,2096894,0,[2096893,131071,31223,13183,2143,127,73,47]) = true :=
  verify [(13393927,0),(30795487,0)] (by decide +kernel) ⟨b78,b80,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b87 : statePass 73 (1296391501706422256717135674927864125087699272550998738214882125152663503299178942243175151377524571892613120,1296391501735896676180375449763017900863233033863078715335657482502582467686136948983682767789197064097927715,2147483648,0,[2147483647,1281548287,1073733343,31972351,3348481,1048447,47]) = true :=
  verify [] (by decide +kernel) trivial

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b86 : statePass 74 (603679335539425842797912505887385516002634201455395081180558598205756164760877817051101080783421440,603679335834261035553476067872947998687709231186093737614225233028087625612609355988116992533818845,1281548288,0,[1281548287,1073733343,31972351,3348481,1048447,47]) = true :=
  verify [(2147483647,0)] (by decide +kernel) ⟨b87,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b85 : statePass 75 (471054693133362324618011198878356674144013371313087097019756307618551603699600757494906880,471054693730990906902500559366709214514138109246361731209762237408450943224279270554022435,1073733344,0,[1073733343,31972351,3348481,1048447,2143,73,47]) = true :=
  verify [(1281548287,0)] (by decide +kernel) ⟨b86,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b90 : statePass 73 (1814740991624461306247273276842499847705986828230200196987061300152657323304608686103083868220501541341102080,1814740992098196264399814613025900384470615622566051230625592809670779911809592876756004419319285195288064195,2147483648,0,[2147483647,1714422271,1123549183,33554167,31972351,1048447,73,47]) = true :=
  verify [] (by decide +kernel) trivial

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b89 : statePass 74 (845054626289969918433238415439845923197449570628907623229111218896069248814419231425544185666600960,845054626904079174298743618337737397667184947167167522848006492722214387977406040175543380665978685,1714422272,0,[1714422271,1123549183,33554167,31972351,1048447,73,47]) = true :=
  verify [(2147483647,0)] (by decide +kernel) ⟨b90,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b88 : statePass 75 (492909267507445166014057950502317041292758923414702129598273918653379025173104629047623680,492909268153154535344194451576706913688468380359232700872914927691238786979923711091095235,1123549184,0,[1123549183,33554167,31972351,3348481,1048447,73,47]) = true :=
  verify [(1714422271,0)] (by decide +kernel) ⟨b89,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b84 : statePass 76 (438707334335481272543968979022743913356586019659912039594587003548016483783147520,438707335300651930022536851932993585460573807705961992473733059259621914548554045,33554168,0,[33554167,31972351,3348481,1048447,2143,73,47]) = true :=
  verify [(1073733343,0),(1123549183,0)] (by decide +kernel) ⟨b85,b88,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b95 : statePass 72 (529450681238547333965720519222162093198298445176865654359008837446558139379263588254264342072159745169480197100011520,529450681252267364680857799861346068488955656009833757577217617672681899120496540091234633688183076747796160334682685,2147483648,0,[2147483647,1714422271,1123549183,255778807,38273023,4194271,1048447,47]) = true :=
  verify [] (by decide +kernel) trivial

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b94 : statePass 73 (246544685791501465237569305683561644143563902553574021141514572057201591962605523063924322869703054972682240,246544685912696668223270433062974597118762439642379152225142703344032448932774825498466128104668671662204355,1714422272,0,[1714422271,1123549183,255778807,38273023,4194271,1048447,47]) = true :=
  verify [(2147483647,0)] (by decide +kernel) ⟨b95,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b93 : statePass 74 (143806277962015104548040604131606640807547734980413285917411700573848816613253565492600135137361920,143806278116586988867499629595615884949480127024305992712540248693510146855047956559394303449683005,1123549184,0,[1123549183,255778807,38273023,4194271,3348481,1048447,47]) = true :=
  verify [(1714422271,0)] (by decide +kernel) ⟨b94,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b92 : statePass 75 (127992864050725085612309611300119675764499273563099562464202457712655698580662727349370880,127992864302218079996147021892868827754272086034978668764285193462251974113222203784375235,255778808,0,[255778807,38273023,4194271,3348481,1048447,2143,47]) = true :=
  verify [(1123549183,0)] (by decide +kernel) ⟨b93,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b91 : statePass 76 (500404490315417708930403692006101130022074673063217819297220501991923031327375360,500404493255057210412851061162658514371255496687724674406997267221799084054771605,38273024,0,[38273023,31972351,4194271,3348481,1048447,2143,47]) = true :=
  verify [(255778807,0)] (by decide +kernel) ⟨b92,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b83 : statePass 77 (13074600280223943342715843200843004462413909939889197657786865808981360640,13074600698645027606333867621657649419834317678217492106829326421949974635,31972352,0,[31972351,4194271,3348481,1048447,2143,73,47]) = true :=
  verify [(33554167,0),(38273023,0)] (by decide +kernel) ⟨b84,b91,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b82 : statePass 78 (408934578232591188246515089063294575964067640062551471277022904320,408934604109814370745956955797765682599766206689570376192521044885,4194272,0,[4194271,3348481,1048447,31223,2143,73,47]) = true :=
  verify [(31972351,0)] (by decide +kernel) ⟨b83,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b81 : statePass 79 (97498344941050839870784510175614403635259620754817873346560,97498374356309921496717059006860949757363367004557019847435,3348482,0,[3348481,1048447,131071,31223,2143,73,47]) = true :=
  verify [(4194271,0)] (by decide +kernel) ⟨b82,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b76 : statePass 80 (29117177557188851506678103742416534906043879212974080,29117195037484137283955638095859271639099450468602635,1048448,0,[1048447,131071,31223,13183,2143,127,73,47]) = true :=
  verify [(2096893,0),(3348481,0)] (by decide +kernel) ⟨b77,b81,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b103 : statePass 73 (35406175542003125372253424817502128876269361278061196859439596395965457399062079988861168321361390097095637073920,35406175545600247947781912279774542253663845735500021814131874256698805059417826443782695901723088458109798708135,14390638112,0,[14390638111,2147483647,1123549183,4194271,31223,13183,8191,127]) = true :=
  verify [] (by decide +kernel) trivial

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b102 : statePass 74 (2460361748133933296164693715946188952171279594058156582420185898978532898504318943772850558731456348160,2460361748554865590962112429134834926686166997831193103104215380313985929224638150153444290287252881785,2147483648,0,[2147483647,1123549183,449707441,4194271,31223,13183,8191,127]) = true :=
  verify [(14390638111,0)] (by decide +kernel) ⟨b103,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b101 : statePass 75 (1145695218878767125385205129136419367124922384535035389671188732133495108459293350471579729920,1145695219608284910475088907224090692545407307509612483258278976926703427988729243232949419655,1123549184,0,[1123549183,449707441,4194271,31223,13183,8191,127]) = true :=
  verify [(2147483647,0)] (by decide +kernel) ⟨b102,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b100 : statePass 76 (1019710783643599820713505256870374236438342146074697687352144196059952021165184122880,1019710785200477432482000129071421960657869400550854642255815673470792268814038417785,449707442,0,[449707441,4194271,31223,13183,8191,2143,127]) = true :=
  verify [(1123549183,0)] (by decide +kernel) ⟨b101,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b99 : statePass 77 (2267498129692058377618543517165931704635526458720907018817234063162228080640,2267498138196199943424996894973374391325380361119829996888612019810435533385,224853722,0,[224853721,4194271,31223,13183,8191,2143,127]) = true :=
  verify [(449707441,0)] (by decide +kernel) ⟨b100,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b98 : statePass 78 (10084325531832016450314945274358997289071009723916898377235819397120,10084325614501171378991753020504269935232160828327275032680522195185,112426862,0,[112426861,4194271,31223,13183,8191,2143,127]) = true :=
  verify [(224853721,0)] (by decide +kernel) ⟨b99,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b97 : statePass 79 (89696762432380407898558489290210708621139045256968022261760,89696763965518626184820307493102292834024431477520972792085,4194272,0,[4194271,770047,31223,13183,8191,2143,127,73]) = true :=
  verify [(112426861,0)] (by decide +kernel) ⟨b98,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b96 : statePass 80 (21385537807843746876349099269244032962368450414510080,21385543272124911858299167481810854099323680200330635,770048,0,[770047,131071,31223,13183,8191,2143,127,73]) = true :=
  verify [(4194271,0)] (by decide +kernel) ⟨b97,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b75 : statePass 81 (27771694501957990769859929860533412154006568960,27771737662928252247329276630921040013562393205,131072,0,[131071,31223,13183,8191,2143,127,73,47]) = true :=
  verify [(1048447,0),(770047,0)] (by decide +kernel) ⟨b76,b96,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b106 : statePass 79 (15263865053384654114533808900057080761516134448783698165760,15263888764999395137691538763340950199991018413567013111935,524288,0,[524287,524221,31223,13183,2143,127,73,47]) = true :=
  verify [] (by decide +kernel) trivial

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b105 : statePass 80 (29113512141007717351024263191332017443687695405547520,29113612897133430998082231227058748738746179885381505,524222,0,[524221,31223,13183,2143,127,73,47]) = true :=
  verify [(524287,0)] (by decide +kernel) ⟨b106,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b104 : statePass 81 (55536608805062964452129561886628217517936476160,55536906947896843121664777311589479892538032405,262112,0,[262111,31223,13183,2143,127,73,47]) = true :=
  verify [(524221,0)] (by decide +kernel) ⟨b105,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b74 : statePass 82 (211881214156783987196807326206462189895680,211883159989076548186320975890326922153355,31224,0,[31223,13183,8191,2143,127,73,47]) = true :=
  verify [(131071,0),(262111,0)] (by decide +kernel) ⟨b75,b104,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b73 : statePass 83 (6785844675787342659390447290752696320,6786124331072496178660634016280527885,13184,0,[13183,8191,3903,2143,127,73,47]) = true :=
  verify [(31223,0)] (by decide +kernel) ⟨b74,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b110 : statePass 80 (2883436971342088142479650449541864175338833219420160,2883494841970870769511069337485135908029434318501435,131072,0,[131071,52321,31223,8191,2143,73,47]) = true :=
  verify [] (by decide +kernel) trivial

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b109 : statePass 81 (21998878260361390247189715954146302607260385280,21999487620990690309153583458470110917208492485,52322,0,[52321,31223,8191,2143,73,47]) = true :=
  verify [(131071,0)] (by decide +kernel) ⟨b110,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b108 : statePass 82 (420451784342368224593664537940948408074240,420471466925148416680751198533478162061285,31224,0,[31223,26161,8191,2143,73,47]) = true :=
  verify [(52321,0)] (by decide +kernel) ⟨b109,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b107 : statePass 83 (13465660528515508089727918842587381760,13466722189576543467339819957514593795,26162,0,[26161,8191,3903,2143,73,47]) = true :=
  verify [(31223,0)] (by decide +kernel) ⟨b108,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b116 : statePass 78 (179043522388380406652932662221682575523224573712506107417067016683520,179043535304667249746319339084746428930953343115384292007789521782235,16777184,0,[16777183,7698631,4194271,8191,3903,2143,127,47]) = true :=
  verify [] (by decide +kernel) trivial

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b115 : statePass 79 (10671845906224811425620215062413488194635319831534666808033280,10671847312189850331031099743308899290837641999576704385223045,7698632,0,[7698631,4194271,524287,8191,3903,2143,127,47]) = true :=
  verify [(16777183,0)] (by decide +kernel) ⟨b116,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b122 : statePass 74 (93485111234565250269350698907536288293777663604836392709338401403801011780461144942754377231111290880,93485111360916263034988677777565486727856691086523799623927526160887393248333921100398040057125813995,1073733344,0,[1073733343,306151423,53995063,16777183,3903,2143,127,47]) = true :=
  verify [] (by decide +kernel) trivial

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b121 : statePass 75 (87065482092884739797510376009647594862973412144343719579354333065958145172830867160584683520,87065482291645909178950287825387468411565096648510988471676366821075233432826273981507566965,306151424,0,[306151423,53995063,33554167,16777183,3903,2143,127,47]) = true :=
  verify [(1073733343,0)] (by decide +kernel) ⟨b122,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b123 : statePass 75 (72174196640003212143399036529417293477191352993418266457531599808123727920324669981914562560,72174196756128909755590111113978280180084568505866973850789732496618767256005038551294546805,253788672,0,[253788671,53995063,33554167,16777183,9343,2143,47]) = true :=
  verify [] (by decide +kernel) trivial

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b120 : statePass 76 (284386990448506748730688170862950468794727579461932274335442362881049820538580500480,284386992026641369486465812786333083323820110574860821312192191969903838836072546955,53995064,0,[53995063,33554167,16777183,9343,3903,2143,127,47]) = true :=
  verify [(306151423,0),(253788671,0)] (by decide +kernel) ⟨b121,b123,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b119 : statePass 77 (5266907183377109224848555987690846496537675730172896439856842523254529720320,5266907310148732847787691492948773544792791714584365265250124663617928158285,33554168,0,[33554167,16777183,6749383,9343,3903,2143,127,47]) = true :=
  verify [(53995063,0)] (by decide +kernel) ⟨b120,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b118 : statePass 78 (156967300854460442137875568474558704496492827066160497254971201290240,156967309310606126737930686610362687435894078806497126429934161787355,16777184,0,[16777183,6749383,4194271,9343,3903,2143,127,47]) = true :=
  verify [(33554167,0)] (by decide +kernel) ⟨b119,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b117 : statePass 79 (9355998053932080743578634440354156245559017953558862873231360,9355999115620669258833898790420458990993546342463876470199685,6749384,0,[6749383,4194271,524287,9343,3903,2143,127,47]) = true :=
  verify [(16777183,0)] (by decide +kernel) ⟨b118,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b114 : statePass 80 (1386200289379309392320637622685886037238215806591959040,1386200652062665470137625734147915296997302767151290195,4194272,0,[4194271,524287,9343,8191,3903,2143,127,103,47]) = true :=
  verify [(7698631,0),(6749383,0)] (by decide +kernel) ⟨b115,b117,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b127 : statePass 77 (14978532584560520813400809815575648094477209057731094805186743751709205756641280,14978532586979320638125916841829201983582039079497185383051418023765473942093515,25229852672,0,[25229852671,108003121,4194271,3965447,9343,2143]) = true :=
  verify [] (by decide +kernel) trivial

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b126 : statePass 78 (593682919170734696765842843189458958029590869651000346720801642250240,593682919290136216195184806270769918741315787507365955440755733446965,108003122,0,[108003121,4194271,3965447,9343,8191,2143,47]) = true :=
  verify [(25229852671,0)] (by decide +kernel) ⟨b127,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b128 : statePass 78 (621223106658029706102412439210742780283886092574288506512283438940160,621223107037964475716510273084846036133365536710457312077278966509755,113013248,0,[113013247,4194271,3965447,524287,9343,8191,47]) = true :=
  verify [] (by decide +kernel) trivial

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b125 : statePass 79 (5496905165118603671159087819604501414594208393818470791249920,5496905217119940600560837554599648270732063266091782249892165,4194272,0,[4194271,3965447,524287,9343,8191,2143,103,47]) = true :=
  verify [(108003121,0),(113013247,0)] (by decide +kernel) ⟨b126,b128,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b131 : statePass 77 (10740052732437445979008846743905457285208272508054311363918184482333901455360,10740053190193685871703603559197053612964226705231987669699922951560477481645,63447152,0,[63447151,16777183,7698631,131071,8191,2143,47]) = true :=
  verify [] (by decide +kernel) trivial

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b130 : statePass 78 (169275568625010086804350914662102678544314684259654576204116844871680,169275578507751843289285023360576956606991332128246194532831315807395,16777184,0,[16777183,7698631,3965447,131071,8191,2143,47]) = true :=
  verify [(63447151,0)] (by decide +kernel) ⟨b131,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b129 : statePass 79 (10089629381486791037420279509487568267971233090109435302379520,10089630571935219594927528856338811861740515802220563162053565,7698632,0,[7698631,3965447,524287,131071,8191,2143,47]) = true :=
  verify [(16777183,0)] (by decide +kernel) ⟨b130,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b135 : statePass 76 (508406449280646806641007131681373997938663814871927065670718079901520429241052692480,508406452246048057657048269060805430037386775303674943758306689802235038354595552555,63447152,0,[63447151,53995063,16777183,131071,9343,2143,47]) = true :=
  verify [] (by decide +kernel) trivial

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b137 : statePass 75 (164631060717948652178439555062944209257908318866836937393178209680651343157994233810932203520,164631061282016423186859205174453270466022668695265772827317787470513480785194328842413653765,306151424,0,[306151423,67108351,53995063,16777183,3965447,2143,47]) = true :=
  verify [] (by decide +kernel) trivial

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b136 : statePass 76 (537743899953078944942093606146167098206632280328171648135721915442246458922216980480,537743903551989772024868900166612227263835610835183911026008157638102765849938018555,67108352,0,[67108351,53995063,16777183,3965447,9343,2143,47]) = true :=
  verify [(306151423,0)] (by decide +kernel) ⟨b137,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b134 : statePass 77 (8013069669079028269716615990602288940229560104950448613843503643812419338240,8013069842112344140669898149734184755394088149106568138233767026075529196805,53995064,0,[53995063,16777183,3965447,131071,9343,2143,47]) = true :=
  verify [(63447151,0),(67108351,0)] (by decide +kernel) ⟨b135,b136,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b133 : statePass 78 (148403744258531266297167755752679336396926209865228581150371516252160,148403750211613682915230567463810251603819559375392675034637278339235,16777184,0,[16777183,6749383,3965447,131071,9343,2143,47]) = true :=
  verify [(53995063,0)] (by decide +kernel) ⟨b134,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b132 : statePass 79 (8845569331452242897089747346913483001493350127484360972042240,8845570213522358486238754590911373596140636921907132743002045,6749384,0,[6749383,3965447,524287,131071,9343,2143,47]) = true :=
  verify [(16777183,0)] (by decide +kernel) ⟨b133,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b124 : statePass 80 (1310574317812150397293997103574708892173470960829071360,1310574642678057903402245003863519612998793655939681115,3965448,0,[3965447,524287,131071,9343,8191,2143,103,47]) = true :=
  verify [(4194271,0),(7698631,0),(6749383,0)] (by decide +kernel) ⟨b125,b129,b132,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b113 : statePass 81 (330498424846864817618084287973189635111460536320,330498590115580388138397765463394067049387788045,524288,0,[524287,131071,9343,8191,3903,2143,127,103,47]) = true :=
  verify [(4194271,0),(3965447,0)] (by decide +kernel) ⟨b114,b124,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b143 : statePass 76 (15456795224600912338252861847296090761027513985998490947401765413373591986907381760,15456795356957884300631446127076545370195537324089421322095355318483571986380809145,54001664,0,[54001663,33554167,2096893,1467527,9343,2143,127]) = true :=
  verify [] (by decide +kernel) trivial

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b142 : statePass 77 (286228128536944941886473384362676134591473218047475184235096263207252131840,286228136288282164581328655139315716447390468772960220171281675501059513415,33554168,0,[33554167,2096893,1467527,9343,2143,127,103]) = true :=
  verify [(54001663,0)] (by decide +kernel) ⟨b143,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b141 : statePass 78 (8530330078127550112000195754002189373060098466678571324882687098880,8530330563362880222338067732073805213146565932420859089462172477745,4194272,0,[4194271,2096893,1467527,9343,2143,127,103]) = true :=
  verify [(33554167,0)] (by decide +kernel) ⟨b142,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b140 : statePass 79 (2033804693192895003471447668153660366580922378586455843799040,2033805293783563394529840282631667151013028469648446437882095,2096894,0,[2096893,1467527,131071,9343,2143,127,103]) = true :=
  verify [(4194271,0)] (by decide +kernel) ⟨b141,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b139 : statePass 80 (969912972803057762324393921749816808375112131841884160,969913721770049017536822471452604949805749968953325915,1467528,0,[1467527,1048447,131071,9343,2143,127,103]) = true :=
  verify [(2096893,0)] (by decide +kernel) ⟨b140,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b138 : statePass 81 (660916161601726006130304785837010815722161438720,660917122322143999760701146522418292682689973645,1048448,0,[1048447,131071,9343,3903,2143,127,103,47]) = true :=
  verify [(1467527,0)] (by decide +kernel) ⟨b139,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b148 : statePass 77 (64776545862974072271286769771088021563996842076319053167193771192182143713280,64776546260915481462336763323989781384518128438665082583192797091793440815365,246356192,0,[246356191,67108351,1048447,770047,3903,2143,127]) = true :=
  verify [] (by decide +kernel) trivial

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b152 : statePass 74 (22274181757551584752280249311970196758609892142611286809496135379823893320027847936845616547040812072960,22274181771553193892243576140846672323611730610216443107756863794636725510914833295027459972715607557915,1123549184,0,[1123549183,985424767,391183873,67108351,1048447,3903]) = true :=
  verify [] (by decide +kernel) trivial

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b151 : statePass 75 (19824839067794280692815891281863275118190012536746488179992426018996506449358827478660352573440,19824839097901060813858093598779887434275078468208403394617451112183956357266856999732658764005,985424768,0,[985424767,391183873,67108351,1048447,3903,2143]) = true :=
  verify [(1123549183,0)] (by decide +kernel) ⟨b152,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b150 : statePass 76 (20118064525646549095887846896358175480921149869805675698210607609769867738253182894080,20118064576614260004546946402027956573852865693407524630053722926352993071531818927515,391183874,0,[391183873,67108351,7698631,1048447,3903,2143]) = true :=
  verify [(985424767,0)] (by decide +kernel) ⟨b151,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b153 : statePass 76 (12669770142284981239293041053286922506287933367587187515296467729007475937874951536640,12669770155342566412506040084849719909204442552933289196711642827631845892972099712005,246356192,0,[246356191,195591937,67108351,1048447,3903,2143]) = true :=
  verify [] (by decide +kernel) trivial

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b149 : statePass 77 (51428665297298398082452261046829797183615881542718388484006392374369368145920,51428665559058616929606774464416524077547710391955561598659571853957775686555,195591938,0,[195591937,67108351,7698631,1048447,3903,2143]) = true :=
  verify [(391183873,0),(246356191,0)] (by decide +kernel) ⟨b150,b153,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b154 : statePass 77 (66730831556737505392849606278108783999365120738441740289602711335689760276480,66730831974617432218910965864206388201372198484170086567435794258967587102565,253788672,0,[253788671,67108351,7698631,1048447,770047,2143]) = true :=
  verify [] (by decide +kernel) trivial

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b147 : statePass 78 (262938574172205390604863586181296476461191777458222171120398594211840,262938576854825140003633045795832187487093143271829050901313850447515,67108352,0,[67108351,7698631,1048447,770047,3903,2143,127]) = true :=
  verify [(246356191,0),(195591937,0),(253788671,0)] (by decide +kernel) ⟨b148,b149,b154,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b146 : statePass 79 (3918119970703577858756888951486939754699858781485532100689920,3918120069063016315266531370973966973008964909178427747409765,7698632,0,[7698631,1048447,770047,131071,3903,2143,127]) = true :=
  verify [(67108351,0)] (by decide +kernel) ⟨b147,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b145 : statePass 80 (508937168409085907568628939724218504625218971563458560,508937247292800020583728635776148639025427366135411315,1048448,0,[1048447,770047,131071,9343,3903,2143,127,103]) = true :=
  verify [(7698631,0)] (by decide +kernel) ⟨b146,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b144 : statePass 81 (485419561493832700876561297960622276569957662720,485420099721588235345924625447112385295038629645,770048,0,[770047,131071,9343,8191,3903,2143,127,103]) = true :=
  verify [(1048447,0)] (by decide +kernel) ⟨b145,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b112 : statePass 82 (630375718778352389560860229441050787184640,630377236352570992869168538345208000674035,131072,0,[131071,9343,8191,3903,2143,127,103,47]) = true :=
  verify [(524287,0),(1048447,0),(770047,0)] (by decide +kernel) ⟨b113,b138,b144,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b155 : statePass 82 (2521502875113409558243440917764203148738560,2521523373710282122959295080249590428465395,524288,0,[524287,9343,8191,3903,2143,127,103,47]) = true :=
  verify [] (by decide +kernel) trivial

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b158 : statePass 80 (346466792067180010385640635441049483839502913728675840,346467625917320150188649854834557633308530213980674745,524288,0,[524287,524221,9343,3903,2143,127,103,47]) = true :=
  verify [] (by decide +kernel) trivial

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b157 : statePass 81 (660832962164268513461381216890429465941434695680,660835813051477816899236210004363322585778808135,524222,0,[524221,9343,3903,2143,127,103,47]) = true :=
  verify [(524287,0)] (by decide +kernel) ⟨b158,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b156 : statePass 82 (1260597537234737407932862826990148192829440,1260605380271827753751254165713245601732435,262112,0,[262111,9343,3903,2143,127,103,47]) = true :=
  verify [(524221,0)] (by decide +kernel) ⟨b157,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b160 : statePass 81 (531895902487923065854104400956852069007506800640,531897705020568041863402582113089353751775817485,524288,0,[524287,210943,9343,8191,3903,2143,127,47]) = true :=
  verify [] (by decide +kernel) trivial

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b159 : statePass 82 (1014510922408910876949509431756691110625280,1014516295503356066168725492169535681319155,210944,0,[210943,9343,8191,3903,2143,127,47]) = true :=
  verify [(524287,0)] (by decide +kernel) ⟨b160,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b111 : statePass 83 (4809385061480349651800996623543173120,4809433332717160873642289586141923085,9344,0,[9343,8191,3903,2143,127,103,47]) = true :=
  verify [(131071,0),(524287,0),(262111,0),(210943,0)] (by decide +kernel) ⟨b112,b155,b156,b159,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b161 : statePass 83 (9543623481375068840292602674843484160,9544225989715174971444042728958299895,18542,0,[18541,8191,3903,2143,103,47]) = true :=
  verify [] (by decide +kernel) trivial

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b169 : statePass 76 (146549675316715810507005841613735390735026088994390282214072954749272016814080,146549676589065840677333501107483287191452337003087060456338284068383405619055,4194272,0,[4194271,2096893,1048573,31223,13723,2143,127,103]) = true :=
  verify [] (by decide +kernel) trivial

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b168 : statePass 77 (34940431931147004893103223065584537849482839690508932709674755177840640,34940440565014955084526846526484170238750032366312777704716334273198705,2096894,0,[2096893,1048573,131071,31223,13723,2143,127,103]) = true :=
  verify [(4194271,0)] (by decide +kernel) ⟨b169,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b167 : statePass 78 (16662946210512789341332095502006557245851645190700594646021570560,16662958274463673198645255874517283542245614042448888762906039685,1048574,0,[1048573,1048447,131071,31223,13723,2143,127,103]) = true :=
  verify [(2096893,0)] (by decide +kernel) ⟨b168,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b166 : statePass 79 (15891054146405298377922870013948998588417837168097430077440,15891080806451885752012741005649853221707610287933113634345,1048448,0,[1048447,524287,131071,31223,13723,2143,127,103]) = true :=
  verify [(1048573,0)] (by decide +kernel) ⟨b167,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b165 : statePass 80 (15156740388083432252169749967522469963620358060769280,15156780272585915885126039757517407386074460881602135,524288,0,[524287,131071,31223,13723,8191,2143,127,103]) = true :=
  verify [(1048447,0)] (by decide +kernel) ⟨b166,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b164 : statePass 81 (28909188057104935173358440337223949362984386560,28909319270906804641591417978163500880385096105,131072,0,[131071,31223,13723,8191,2143,127,103]) = true :=
  verify [(524287,0)] (by decide +kernel) ⟨b165,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b163 : statePass 82 (220559601265754205119006655404845805076480,220562285104308387374716130785326280263255,31224,0,[31223,13723,8191,2143,127,103]) = true :=
  verify [(131071,0)] (by decide +kernel) ⟨b164,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b162 : statePass 83 (7063784309049263551082713790829035520,7064096502716215205928838701768769185,13724,0,[13723,8191,3903,2143,127,103]) = true :=
  verify [(31223,0)] (by decide +kernel) ⟨b163,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b19 : statePass 84 (514703024559112762393086111252480,514763280821701902348527195348595,8192,0,[8191,3903,2143,127,103,73,47]) = true :=
  verify [(16381,0),(13183,0),(26161,0),(9343,0),(18541,0),(13723,0)] (by decide +kernel) ⟨b20,b73,b107,b111,b161,b162,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b18 : statePass 85 (62829959052626069628062269440,62844986060517873562266780045,3904,0,[3903,2143,127,103,73,47]) = true :=
  verify [(8191,0)] (by decide +kernel) ⟨b19,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b16 : statePass 86 (16093739511430857998991360,16101713056755796454590515,2144,0,[2143,127,103,73,61,47]) = true :=
  verify [(8191,0),(3903,0)] (by decide +kernel) ⟨b17,b18,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b172 : statePass 84 (1582519747151898941089190133104640,1582917787365838097973727684707315,13184,0,[13183,8191,1951,127,73,67,47]) = true :=
  verify [] (by decide +kernel) trivial

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b181 : statePass 76 (967632417187701794433741965148493772364588641583477974791846403317432320,967633539066376027660494477587526202665655028271452709242113276401878745,524288,0,[524287,499423,274423,52321,16381,9343,47]) = true :=
  verify [] (by decide +kernel) trivial

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b180 : statePass 77 (1845612367988017643802150659844386620263268740813213300307934576640,1845618028038795597946343276845556351131450957722493041487035300135,499424,0,[499423,274423,52321,16381,9343,47]) = true :=
  verify [(524287,0)] (by decide +kernel) ⟨b181,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b179 : statePass 78 (3695481931160732451388300642028389945744034609496566645391360,3695500663843666787365306116950073086604843905311715803010745,274424,0,[274423,52321,16381,15607,9343,47]) = true :=
  verify [(499423,0)] (by decide +kernel) ⟨b180,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b178 : statePass 79 (13466321936713743883145426937980606454770845878992240640,13466439270191153027863211600157687535683393539578372815,52322,0,[52321,34303,16381,15607,9343,47]) = true :=
  verify [(274423,0)] (by decide +kernel) ⟨b179,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b177 : statePass 80 (257373990610331101317713905010905669790352927621120,257381152313433478485946591237890857125884320628015,34304,0,[34303,26161,16381,15607,9343,47]) = true :=
  verify [(52321,0)] (by decide +kernel) ⟨b178,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b176 : statePass 81 (7502739931504521377032238369021270691183329280,7503167428896407850215625200066782996410935505,26162,0,[26161,16381,15607,9343,67,47]) = true :=
  verify [(34303,0)] (by decide +kernel) ⟨b177,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b175 : statePass 82 (286780060068210434104129591354685065789440,286807363208455634349437146900607124972705,16382,0,[16381,15607,9343,127,103,67,47]) = true :=
  verify [(26161,0)] (by decide +kernel) ⟨b176,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b174 : statePass 83 (17505802714455526437805493306964049920,17508538136161140000576103223283506805,15608,0,[15607,9343,8191,127,103,67,47]) = true :=
  verify [(16381,0)] (by decide +kernel) ⟨b175,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b185 : statePass 80 (495571214262506142201131110553376247954535476101120,495577022146507824233912150617821128400211849036065,131072,0,[131071,16381,15607,13183,9343,127,67,47]) = true :=
  verify [] (by decide +kernel) trivial

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b186 : statePass 80 (257373990610331101317713905010905669790352927621120,257375189588352374693308466439606793503756138091065,68072,0,[68071,16381,15607,13183,9343,47]) = true :=
  verify [] (by decide +kernel) trivial

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b184 : statePass 81 (3780908311939286363228844532420167907367976960,3780981469177070627628629907590703728515170015,16382,0,[16381,15607,13183,9343,127,67,47]) = true :=
  verify [(131071,0),(68071,0)] (by decide +kernel) ⟨b185,b186,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b183 : statePass 82 (230796502987381660556027623759014034145280,230815058249012308627594768792546470210315,15608,0,[15607,13183,9343,8191,127,67,47]) = true :=
  verify [(16381,0)] (by decide +kernel) ⟨b184,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b182 : statePass 83 (14787064517387343705537392603729756160,14789200887359025349368537758220444045,13184,0,[13183,9343,8191,1951,127,67,47]) = true :=
  verify [(15607,0)] (by decide +kernel) ⟨b183,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b173 : statePass 84 (1121591665457171094170008540938240,1121838799010773370960216776016115,9344,0,[9343,8191,1951,127,103,67,47]) = true :=
  verify [(15607,0),(13183,0)] (by decide +kernel) ⟨b174,b182,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b171 : statePass 85 (120033354608002043468536872960,120072653217464772659768465805,8192,0,[8191,1951,127,103,73,67,47]) = true :=
  verify [(13183,0),(9343,0)] (by decide +kernel) ⟨b172,b173,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b194 : statePass 78 (1388443240381714615810782171223691337455172934311840611964026880,1388443722144379310266351629391712690747470930995662821543559835,1048574,0,[1048573,499423,26161,16381,6297,73]) = true :=
  verify [] (by decide +kernel) trivial

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b193 : statePass 79 (1324125183708269150113184354393386959294406436085427077120,1324126905942055832322929952794619631391873461357161419895,524288,0,[524287,499423,26161,16381,6297,73]) = true :=
  verify [(1048573,0)] (by decide +kernel) ⟨b194,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b192 : statePass 80 (2525568358818567562319153507982992094601452705546240,2525576460873635684888105088996331458517707784776585,499424,0,[499423,26161,16381,6297,73]) = true :=
  verify [(524287,0)] (by decide +kernel) ⟨b193,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b191 : statePass 81 (5056962338250800046291634979462324787357941760,5056988686691713607279010155712354974676191895,26162,0,[26161,16381,15607,6297,73]) = true :=
  verify [(499423,0)] (by decide +kernel) ⟨b192,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b190 : statePass 82 (193294180041694061856571935611280666132480,193302575845407805790260699350650012410695,16382,0,[16381,15607,6297,127,103,73]) = true :=
  verify [(26161,0)] (by decide +kernel) ⟨b191,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b189 : statePass 83 (11799180810749240743289704285879664640,11800413640523033135355637589319944595,15608,0,[15607,8191,6297,127,103,73]) = true :=
  verify [(16381,0)] (by decide +kernel) ⟨b190,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b197 : statePass 81 (20389612723754498779975707696173875018302750720,20390040850579618178217992443834773019962242835,131072,0,[131071,15607,13183,8191,6297,127,73]) = true :=
  verify [] (by decide +kernel) trivial

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b199 : statePass 80 (1512256796495423665513238288409823962357478415400960,1512268159764938541423893845581893610571539664343445,131072,0,[131071,74167,15607,13183,8191,6297]) = true :=
  verify [] (by decide +kernel) trivial

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b198 : statePass 81 (11537603733027829479318529422072021197185351680,11537778454157964320283616098007138196638002795,74168,0,[74167,15607,13183,8191,6297]) = true :=
  verify [(131071,0)] (by decide +kernel) ⟨b199,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b196 : statePass 82 (155560399808917989959531461305037498613760,155564853023015145823393370340004829595885,15608,0,[15607,13183,8191,6297,127,73]) = true :=
  verify [(131071,0),(74167,0)] (by decide +kernel) ⟨b197,b198,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b195 : statePass 83 (9966709367562659530979719458293022720,9967633307042682502940563230601962555,13184,0,[13183,8191,6297,1951,127,73]) = true :=
  verify [(15607,0)] (by decide +kernel) ⟨b196,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b205 : statePass 78 (19882702865102614407948569263759028858789653338808398231290334695915520,19882702968381990828135146834078161446864309295314042875717507761479255,206340032,0,[206340031,33548287,7698631,1951,127]) = true :=
  verify [] (by decide +kernel) trivial

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b204 : statePass 79 (96358921108932533304776114718054462930342345487318710076047360,96358922076453457681874375768016441980976097145754731788896105,33548288,0,[33548287,7698631,3224063,1951,127]) = true :=
  verify [(206340031,0)] (by decide +kernel) ⟨b205,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b203 : statePass 80 (2872245555687745774233728848341067744808389193729310720,2872245670142665039257425446730452794235845697449611415,7698632,0,[7698631,3224063,16381,1951,127]) = true :=
  verify [(33548287,0)] (by decide +kernel) ⟨b204,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b202 : statePass 81 (373085186522455648514402149413177269001608232960,373085249850611756721087872211364954916769708465,3224064,0,[3224063,16381,9343,1951,127,103]) = true :=
  verify [(7698631,0)] (by decide +kernel) ⟨b203,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b206 : statePass 81 (462372049487254864380878890586062475351524638720,462372155665024943342405093615640807272787825585,3995648,0,[3995647,16381,9343,6297,127,103]) = true :=
  verify [] (by decide +kernel) trivial

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b201 : statePass 82 (115718914550845035493837017321361259888640,115718970085451728679336561416872112895055,16382,0,[16381,9343,6297,1951,127,103]) = true :=
  verify [(3224063,0),(3995647,0)] (by decide +kernel) ⟨b202,b206,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b211 : statePass 78 (11145152047350105781396781189846829612933410819219922964111687680,11145161516641591818630944706801259923149058337164599757600444735,2096894,0,[2096893,524287,52321,9343,6297,1951]) = true :=
  verify [] (by decide +kernel) trivial

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b210 : statePass 79 (5315076511902893413494807648763757067802860239582889246720,5315083562509671127058435841409771468143132881441542204395,1048448,0,[1048447,524287,52321,9343,6297,1951]) = true :=
  verify [(2096893,0)] (by decide +kernel) ⟨b211,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b209 : statePass 80 (5069470791019576949447953211569631558077139008880640,5069482351048427938711671492607419801042048745851285,524288,0,[524287,52321,9343,8191,6297,1951]) = true :=
  verify [(1048447,0)] (by decide +kernel) ⟨b210,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b208 : statePass 81 (9669248182334092997451692984713805309442785280,9669288674043849911807219123509489651740456555,52322,0,[52321,9343,8191,6297,1951]) = true :=
  verify [(524287,0)] (by decide +kernel) ⟨b209,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b207 : statePass 82 (184802725093346833023425958195669227274240,184807031097338543066975385094120709690955,26162,0,[26161,9343,8191,6297,1951]) = true :=
  verify [(52321,0)] (by decide +kernel) ⟨b208,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b200 : statePass 83 (7063784309049263551082713790829035520,7064218917370839916936485038573476155,9344,0,[9343,8191,6297,1951,127,103]) = true :=
  verify [(16381,0),(26161,0)] (by decide +kernel) ⟨b201,b207,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b188 : statePass 84 (755970067321196869764845225902080,756097497310375673438562029174085,8192,0,[8191,6297,1951,127,103,73]) = true :=
  verify [(15607,0),(13183,0),(9343,0)] (by decide +kernel) ⟨b189,b195,b200,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b187 : statePass 85 (92281502358544539766216458240,92308325883332398173429621435,6298,0,[6297,1951,127,103,73]) = true :=
  verify [(8191,0)] (by decide +kernel) ⟨b188,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b170 : statePass 86 (14652509107422124446842880,14659095741358170267338355,1952,0,[1951,127,103,73,67,47]) = true :=
  verify [(8191,0),(6297,0)] (by decide +kernel) ⟨b171,b187,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b213 : statePass 85 (240066709216004086937073745920,240206850593421326340889965165,8192,0,[8191,3903,127,103,73,67,47]) = true :=
  verify [] (by decide +kernel) trivial

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b212 : statePass 86 (29305018214844248893685760,29325705114567369837735315,3904,0,[3903,127,103,73,67,47]) = true :=
  verify [(8191,0)] (by decide +kernel) ⟨b213,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b15 : statePass 87 (7506408354212153917440,7513631851029303058605,128,0,[127,103,73,67,61,47]) = true :=
  verify [(2143,0),(1951,0),(3903,0)] (by decide +kernel) ⟨b16,b170,b212,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b14 : statePass 88 (58643815267282452480,59162455519915772115,104,0,[103,73,67,61,47]) = true :=
  verify [(127,0)] (by decide +kernel) ⟨b15,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b13 : statePass 89 (563882839108485120,574392772038017205,74,0,[73,67,61,47,13]) = true :=
  verify [(103,0)] (by decide +kernel) ⟨b14,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b12 : statePass 90 (7620038366330880,7868394137507085,68,0,[67,61,47,37,13]) = true :=
  verify [(73,0)] (by decide +kernel) ⟨b13,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b11 : statePass 91 (112059387740160,117438718470255,62,0,[61,47,37,17,13]) = true :=
  verify [(67,0)] (by decide +kernel) ⟨b12,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b10 : statePass 92 (1807409479680,1925224892955,48,0,[47,37,31,17,13]) = true :=
  verify [(61,0)] (by decide +kernel) ⟨b11,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b214 : statePass 92 (2334570577920,2498696137665,62,1,[61,37,17,13]) = true :=
  verify [] (by decide +kernel) trivial

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b9 : statePass 93 (37654364160,40962231765,38,1,[37,31,17,13]) = true :=
  verify [(47,1),(61,0)] (by decide +kernel) ⟨b10,b214,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b8 : statePass 94 (990904320,1107087345,32,1,[31,19,17,13]) = true :=
  verify [(37,0)] (by decide +kernel) ⟨b9,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b7 : statePass 95 (30965760,35712495,20,1,[19,17,13]) = true :=
  verify [(31,0)] (by decide +kernel) ⟨b8,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b6 : statePass 96 (1548288,1879605,18,1,[17,13,5]) = true :=
  verify [(19,0)] (by decide +kernel) ⟨b7,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b217 : statePass 94 (2091909120,2409543045,38,3,[37,31,13]) = true :=
  verify [] (by decide +kernel) trivial

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b216 : statePass 95 (55050240,65122785,32,3,[31,19,13]) = true :=
  verify [(37,0)] (by decide +kernel) ⟨b217,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b215 : statePass 96 (1720320,2100735,20,3,[19,13]) = true :=
  verify [(31,0)] (by decide +kernel) ⟨b216,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b5 : statePass 97 (86016,110565,14,3,[13,5]) = true :=
  verify [(17,2),(19,0)] (by decide +kernel) ⟨b6,b215,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b2 : statePass 98 (6144,8505,8,3,[7,5]) = true :=
  verify [(17,2),(13,0)] (by decide +kernel) ⟨b3,b5,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b1 : statePass 99 (768,1215,6,3,[5]) = true :=
  verify [(7,0)] (by decide +kernel) ⟨b2,trivial⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem b0 : statePass 100 (128,243,5,4,[]) = true :=
  verify [(5,1)] (by decide +kernel) ⟨b1,trivial⟩

theorem checked : statePass 100 (128,243,5,4,[]) = true := b0
end OMA.SupportGap.LinearCertificate.Generated

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R2.H1 := by
  intro P h h23 _ _ _ _ h11
  exact OMA.SupportGap.linear_replay_implies_gap OMA.SupportGap.LinearCertificate.Generated.checked P h h11 h23
