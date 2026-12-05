import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R3

/-!
# A finite range for the repeated odd primes in the terminal branch

For this branch of Erdős #1052, the least repeated odd prime is at most 10^12
and there are at most 190382 distinct repeated odd primes. If the least exceeds
100000001, fewer than 25000 remain. The two residual questions count Mersenne
endpoints and endpoints whose successor is divisible by a specified repeater,
with the least repeater and the cardinality fixed.

The catalogue traversal and rational window comparisons adapt SparsePairFinite
and SparsePairActual from the sixth Fermat branch. The supplier forest bound
is Window1052.forestLeafBound (note 201774, reduction #39881). Here the set of
repeaters has arbitrary cardinality. Removing the first 27 powers of two from
the smooth reciprocal sum gives the tail estimate used in kernelSupport.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R3_H1_R1

namespace ThinKernel

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
theorem walk_sound {walk : List ℕ → ℕ → Bool} {leaf : ℕ → Bool}
    (nilE : ∀ v, walk [] v = if v ≤ 100000000+1 then leaf v else true)
    (consE : ∀ r ds v, walk (r::ds) v = if v ≤ 100000000+1 then walk ds v && walk ds (v*r) else true) (ds : List ℕ) (hs : ∀ r ∈ ds, 0 < r) (v : ℕ)
    (ok : walk ds v = true) {U : Finset ℕ} (hU : ∀ r ∈ U, r ∈ ds)
    (hb : v * (∏ r ∈ U, r) ≤ 100000000 + 1) : leaf (v * (∏ r ∈ U, r)) = true := by
  classical
  have hpos : 0 < ∏ r ∈ U, r := Finset.prod_pos (fun r hr => hs r (hU r hr))
  have hv : v ≤ 100000000+1 := (Nat.le_mul_of_pos_right _ hpos).trans hb
  induction ds generalizing v U with
  | nil =>
    have : U = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun r hr => by simpa using hU r hr)
    subst U
    simpa [nilE,hv] using ok
  | cons r ds ih =>
    simp only [consE,if_pos hv,Bool.and_eq_true] at ok
    have hd : ∀ w ∈ ds, 0 < w := fun w hw => hs w (List.mem_cons_of_mem _ hw)
    by_cases hr : r ∈ U
    · have sub : ∀ w ∈ U.erase r, w ∈ ds := by
        intro w hw
        exact (List.mem_cons.mp (hU w (Finset.mem_of_mem_erase hw))).resolve_left (Finset.ne_of_mem_erase hw)
      have eqn : v * (∏ w ∈ U,w) = v*r * (∏ w ∈ U.erase r,w) := by
        rw [← Finset.mul_prod_erase U (fun w => w) hr, mul_assoc]
      rw [eqn] at hb ⊢
      exact ih hd (v*r) ok.2 sub hb (Finset.prod_pos (fun w hw => hd w (sub w hw)))
        ((Nat.le_mul_of_pos_right _ (Finset.prod_pos (fun w hw => hd w (sub w hw)))).trans hb)
    · have sub : ∀ w ∈ U, w ∈ ds := by
        intro w hw
        exact (List.mem_cons.mp (hU w hw)).resolve_left (by rintro rfl; exact hr hw)
      exact ih hd v ok.1 sub hb hpos hv

/-- Catalogue for a window with no repeated odd prime. The folded traversal and
    gcd certificate adapt the finite check in SparsePairFinite. -/
theorem catalogue {X : Finset ℕ}
    (hp : ∀ q∈X, q.Prime ∧ 49468≤q ∧ q≤100000000 ∧ q%3=1)
    (src : ∀ q∈X, ∀ r, r.Prime → r≠2 → r∣q+1 → r∈({223,7933,19423}:Finset ℕ) ∨ r∈X)
    (sq : ∀ q∈X, ∀ r, r.Prime → r≠2 → ¬ r^2∣q+1) :
    ∀ q∈X, q∈([63463,131071,155383,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351]: List ℕ) := by
  let cat : List ℕ := [63463,131071,155383,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351]
  let ds := [223,7933,19423]++cat
  let bank : ℕ := 21577687357174324376686636096513360684117135207387637920791247287474815
  let leaf (v : ℕ) := decide (v-1∈cat ∨ v-1<49468 ∨ (v-1)%3≠1 ∨
    1<Nat.gcd bank (v-1) ∧ Nat.gcd bank (v-1)<v-1)
  let walk (xs : List ℕ) := xs.foldr (fun r (k : ℕ→Bool) v =>
    if v≤100000000+1 then k v && k (v*r) else true) (fun v => if v≤100000000+1 then leaf v else true)
  have ok : (List.range 27).all (fun j => walk ds (2^j)) = true := by decide +revert +kernel
  have hds : ∀ r∈ds, 0<r := by decide +revert
  have hlive : ∀ r∈({223,7933,19423}:Finset ℕ), r∈ds := by decide +revert
  have hcat : ∀ r∈cat, r∈ds := by decide +revert
  change ∀ q∈X, q∈cat
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro hq
    obtain ⟨pr,lo,hi,mod3⟩ := hp q hq
    obtain ⟨j,u,hu,eqn⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.succ_ne_zero q) 2 (by decide)
    change q+1 = 2^j*u at eqn
    have ud : u ∣ q+1 := by rw [eqn]; exact dvd_mul_left u (2^j)
    have up : 0<u := by by_contra! h; obtain rfl := Nat.eq_zero_of_le_zero h; simp at eqn
    have sf : Squarefree u := Nat.squarefree_iff_prime_squarefree.mpr (by
      intro r rp hr
      have rq : r^2 ∣ q+1 := (by simpa [pow_two] using hr.trans ud)
      have ru : r∣u := (dvd_mul_right r r).trans hr
      by_cases e : r=2
      · exact hu (e ▸ ru)
      exact sq q hq r rp e rq)
    have sub : ∀ r∈u.primeFactors, r∈ds := by
      intro r hr
      obtain ⟨rp,ru,_⟩ := Nat.mem_primeFactors.mp hr
      have r2 : r≠2 := fun e => hu (e ▸ ru)
      have rq := ru.trans ud
      rcases src q hq r rp r2 rq with h|h
      · exact hlive r h
      · apply hcat r (ih r _ h)
        have oddq := pr.odd_of_ne_two (by omega)
        have evenq : 2∣q+1 := by obtain ⟨k,hk⟩ := oddq; exact ⟨k+1,by omega⟩
        have both : 2*r ∣ q+1 := (Nat.coprime_primes Nat.prime_two rp).mpr (Ne.symm r2) |>.mul_dvd_of_dvd_of_dvd evenq rq
        have := Nat.le_of_dvd (Nat.succ_pos q) both
        omega
    have product := Nat.prod_primeFactors_of_squarefree sf
    have powerBound : 2^j ≤ q+1 := by rw [eqn]; exact Nat.le_mul_of_pos_right _ up
    have jlt : j < 27 := by
      by_contra! h
      have too : (2:ℕ)^27 ≤ 2^j := Nat.pow_le_pow_right (by decide) h
      change q ≤ 100000000 at hi
      norm_num at too
      omega
    have w := List.all_eq_true.mp ok j (List.mem_range.mpr jlt)
    have yes : leaf (q+1) = true := by
      rw [eqn,←product]
      exact walk_sound (walk:=walk) (leaf:=leaf) (fun _ => rfl) (fun _ _ _ => rfl) ds hds _ w sub (by rw [product,←eqn]; omega)
    change decide (q+1-1∈cat ∨ q+1-1<49468 ∨ (q+1-1)%3≠1 ∨
      1<Nat.gcd bank (q+1-1) ∧ Nat.gcd bank (q+1-1)<q+1-1) = true at yes
    simp only [Nat.add_sub_cancel, decide_eq_true_eq] at yes
    rcases yes with h|h|h|⟨h1,h2⟩
    · exact h
    · omega
    · contradiction
    · rcases (Nat.dvd_prime pr).mp (Nat.gcd_dvd_right bank q) with h|h <;> omega

/- The product comparison and branch analysis adapt Window1052 and SparsePairFinite. -/
theorem listWeightIdentity (L : List ℕ) (nd : L.Nodup) (pos : ∀ p∈L, 0<p) :
    0 < (L.prod:ℚ) ∧
    (∏ p∈L.toFinset, (1+1/(p:ℚ))) * (L.prod:ℚ) = ((L.map Nat.succ).prod:ℚ) := by
  induction L with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨h,nds⟩ := List.nodup_cons.mp nd
    obtain ⟨dpos,formula⟩ := ih nds (fun x hx => pos x (List.mem_cons_of_mem _ hx))
    have pp : (0:ℚ)<p := by exact_mod_cast pos p (List.mem_cons_self ..)
    have pm : p∉ps.toFinset := by simpa only [List.mem_toFinset] using h
    simp only [List.prod_cons,List.map_cons,Nat.cast_mul,Nat.cast_succ,List.toFinset_cons,
      Finset.prod_insert pm]
    refine ⟨mul_pos pp dpos,?_⟩
    calc
      _ = ((1+1/(p:ℚ))*p) * ((∏ q∈ps.toFinset, (1+1/(q:ℚ))) * (ps.prod:ℚ)) := by ring
      _ = _ := by rw [formula]; field_simp

theorem weightsBySubset {X Y : Finset ℕ} (h : X⊆Y) :
    (∏ p∈X, (1+1/(p:ℚ))) ≤ ∏ p∈Y, (1+1/(p:ℚ)) := by
  apply Finset.prod_le_prod_of_subset_of_one_le h
  · intro p _; positivity
  · intro p _ _; exact le_add_of_nonneg_right (by positivity)

theorem aboveWeightWindow (X : Finset ℕ) (hhi : (∏ p∈X,(1+1/(p:ℚ))) ≤ 34360432957/34359738368)
    (yes : List ℕ) (known : ∀p∈yes, p∈X) (nd : yes.Nodup) (pos : ∀p∈yes,0<p)
    (gt : 34360432957*yes.prod < (yes.map Nat.succ).prod*34359738368) : False := by
  obtain ⟨dp,eq⟩ := listWeightIdentity yes nd pos
  have le := (weightsBySubset (show yes.toFinset ⊆ X from fun _ h => known _ (List.mem_toFinset.mp h))).trans hhi
  have lim := mul_le_mul_of_nonneg_right le dp.le
  rw [eq] at lim
  have gt' : (34360432957:ℚ)*(yes.prod:ℚ) < ((yes.map Nat.succ).prod:ℚ)*34359738368 := by exact_mod_cast gt
  linarith

theorem belowWeightWindow (X : Finset ℕ) (L : List ℕ) (sub : X⊆L.toFinset)
    (nd : L.Nodup) (pos : ∀p∈L,0<p) (floorNat : ℕ)
    (hlo : (floorNat:ℚ)/10000000000000 ≤ ∏p∈X,(1+1/(p:ℚ)))
    (no : List ℕ) (absent : ∀p∈no, p∉X)
    (lt : let avail := L.filter fun p => decide (p∉no)
          (avail.map Nat.succ).prod*10000000000000 < floorNat*avail.prod) : False := by
  let A := L.filter fun p => decide (p∉no)
  have cap : X⊆A.toFinset := by
    intro p hp
    apply List.mem_toFinset.mpr
    exact List.mem_filter.mpr ⟨List.mem_toFinset.mp (sub hp),decide_eq_true (fun h=> absent p h hp)⟩
  obtain ⟨dp,eq⟩ := listWeightIdentity A (nd.filter _) (fun p h=>pos p (List.mem_filter.mp h).1)
  have lim := mul_le_mul_of_nonneg_right (hlo.trans (weightsBySubset cap)) dp.le
  rw [eq] at lim
  have lt' : ((A.map Nat.succ).prod:ℚ)*10000000000000 < (floorNat:ℚ)*(A.prod:ℚ) := by exact_mod_cast lt
  linarith


set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem windowGap {X : Finset ℕ}
    (sub : ∀q∈X, q∈([63463,131071,155383,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351]:List ℕ))
    (src : ∀ q∈X, ∀r:ℕ, r.Prime → r≠2 → r∣q+1 → r∈({223,7933,19423}:Finset ℕ) ∨ r∈X)
    (cap : ∀ p∈X, ∀q∈X, ∀r∈({223,7933,19423}:Finset ℕ)∪X, r∣p+1 → r∣q+1 → p=q)

    (hi : (68719476736/34360432957:ℚ)*(∏p∈X,(1+1/(p:ℚ))) ≤ 2) :
    (68719476736/34360432957:ℚ)*(∏p∈X,(1+1/(p:ℚ))) ≤ 2/(1+(7/5000000:ℚ)) := by
  classical
  by_contra! bad
  have floor : (10000188151741:ℚ)/10000000000000 ≤ ∏p∈X,(1+1/(p:ℚ)) := by linarith
  have ceil : (∏p∈X,(1+1/(p:ℚ))) ≤ 34360432957/34359738368 := by linarith
  have absent (ns : List ℕ) (hn : ∀p∈ns,p∉X)
      (gt : let a := ([63463,131071,155383,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351]:List ℕ).filter fun p => decide (p∉ns)
            (a.map Nat.succ).prod*10000000000000 < 10000188151741*a.prod) : False :=
    belowWeightWindow X ([63463,131071,155383,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351]:List ℕ) (fun p hp => List.mem_toFinset.mpr (sub p hp))
      (by decide) (by decide) 10000188151741 floor ns hn gt
  have yes (ns : List ℕ) (hp : ∀p∈ns,p∈X) (nd : ns.Nodup) (pp : ∀p∈ns,0<p)
      (gt : 34360432957*ns.prod < (ns.map Nat.succ).prod*34359738368) : False :=
    aboveWeightWindow X ceil ns hp nd pp gt
  have need {p r : ℕ} (hp : p∈X) (pr : r.Prime) (r2 : r≠2) (rl : r∉({223,7933,19423}:Finset ℕ)) (d : r∣p+1) : r∈X :=
    (src p hp r pr r2 d).resolve_left rl
  have clash {p t r : ℕ} (ht : t∈X) (hr : r∈({223,7933,19423}:Finset ℕ)∪X) (ne : p≠t) (dp : r∣p+1) (dt : r∣t+1) : p∉X :=
    fun hp => ne (cap p hp t ht r hr dp dt)
  have pr131071 : Nat.Prime 131071 := by norm_num
  have pr1015423 : Nat.Prime 1015423 := by norm_num
  have pr4194271 : Nat.Prime 4194271 := by norm_num
  by_cases m63463 : 63463∈X
  ·
    by_cases m131071 : 131071∈X
    ·
      exact yes [63463,131071] (by intro p h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl|rfl <;> assumption) (by decide) (by decide) (by decide)
    ·
      by_cases m155383 : 155383∈X
      ·
        exact yes [63463,155383] (by intro p h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl|rfl <;> assumption) (by decide) (by decide) (by decide)
      ·
        by_cases m524287 : 524287∈X
        ·
          have m1015423 : 1015423∉X := clash (r:=7933) m63463 (Finset.mem_union_left _ (by decide)) (by decide) (by decide) (by decide)
          by_cases m1048573 : 1048573∈X
          ·
            have m4194271 : 4194271∉X := fun h => m131071 (need h pr131071 (by decide) (by decide) (by decide))
            have m8123383 : 8123383∉X := fun h => m1015423 (need h pr1015423 (by decide) (by decide) (by decide))
            by_cases m8662657 : 8662657∈X
            ·
              have m16777183 : 16777183∉X := clash (r:=524287) m1048573 (Finset.mem_union_right _ m524287) (by decide) (by decide) (by decide)
              by_cases m17325313 : 17325313∈X
              ·
                have m33554167 : 33554167∉X := fun h => m4194271 (need h pr4194271 (by decide) (by decide) (by decide))
                have m67108351 : 67108351∉X := fun h => m131071 (need h pr131071 (by decide) (by decide) (by decide))
                exact absent [131071,155383,1015423,4194271,8123383,16777183,33554167,67108351] (by intro p h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide)
              ·
                exact absent [131071,155383,1015423,4194271,8123383,16777183,17325313] (by intro p h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide)
            ·
              exact absent [131071,155383,1015423,4194271,8123383,8662657] (by intro p h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide)
          ·
            exact absent [131071,155383,1015423,1048573] (by intro p h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl|rfl|rfl|rfl <;> assumption) (by decide)
        ·
          exact absent [131071,155383,524287] (by intro p h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl|rfl|rfl <;> assumption) (by decide)
  ·
    exact absent [63463] (by intro p h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h; subst p; assumption) (by decide)

theorem rankEuler {S : Finset ℕ} (adm : ∀ z∈S, S.card+3≤z)
    (thin : (∏ z∈S, ((z:ℚ)+1)/(z-2-(S.card:ℚ))) ≤ 2101/2097) :
    (∏ z∈S, (z:ℚ)/(z-1)) ≤ 1+4/(2097*((S.card:ℚ)+3)) := by
  let m : ℚ := S.card
  have mn : 0≤ m := by dsimp [m]; positivity
  let w (z : ℕ) : ℚ := (m+3)/((z:ℚ)-2-m)
  have zp {z} (hz : z∈S) : m+3≤(z:ℚ) := by dsimp [m]; exact_mod_cast adm z hz
  have wp {z} (hz : z∈S) : 0≤w z := div_nonneg (by linarith) (by linarith [zp hz])
  have t : (∏ z∈S, (1+w z)) ≤ 2101/2097 := by
    apply le_trans (le_of_eq (Finset.prod_congr rfl ?_)) thin
    intro z hz
    change 1+(m+3)/((z:ℚ)-2-m)=((z:ℚ)+1)/((z:ℚ)-2-m)
    field_simp [show (z:ℚ)-2-m≠0 by linarith [zp hz]]
    ring
  let c : ℚ := 1/(m+3)
  have cp : 0≤c := by dsimp [c]; positivity
  have c1 : c≤1 := by dsimp [c]; exact (div_le_one (by linarith)).mpr (by linarith)
  have each (z : ℕ) (hz : z∈S) : (z:ℚ)/(z-1) ≤ 1+c*w z := by
    have zpos := zp hz
    have ce : c*w z=1/((z:ℚ)-2-m) := by
      dsimp [c,w]; field_simp [show m+3≠0 by linarith]
    rw [ce]
    have e : (z:ℚ)/(z-1) = 1+1/((z:ℚ)-1) := by field_simp [show (z:ℚ)-1≠0 by linarith] <;> ring
    rw [e]
    apply add_le_add_right
    exact (div_le_div_iff₀ (by linarith) (by linarith)).mpr (by linarith)
  have b := (Finset.prod_le_prod (fun z hz => div_nonneg (by positivity) (by linarith [zp hz])) each).trans
    (prod_one_add_mul_le S w c cp c1 (fun _ hz => wp hz))
  apply b.trans
  have h := mul_le_mul_of_nonneg_left (sub_le_sub_right t 1) cp
  change 1 + c*((∏ z∈S, (1+w z))-1) ≤ 1+4/(2097*(m+3))
  have eq : c*((2101:ℚ)/2097-1)=4/(2097*(m+3)) := by dsimp [c]; field_simp [show m+3≠0 by linarith] <;> ring
  linarith

theorem sparseEuler {S : Finset ℕ} (s : S.card<25000) (large : ∀ z∈S, 1000000000000<z) :
    (∏ z∈S, (z:ℚ)/(z-1)) ≤ 1+1/12500000 := by
  let x (z : ℕ) : ℚ := 1/((z:ℚ)-1)
  have zl {z} (hz : z∈S) : (1000000000000:ℚ)<z := by exact_mod_cast large z hz
  have xn (z : ℕ) (hz : z∈S) : 0≤x z := div_nonneg (by norm_num) (by linarith [zl hz])
  have xs : (∑ z∈S,x z) ≤ (1:ℚ)/40000000 := by
    have bd (z : ℕ) (hz : z∈S) : x z≤1/999999999999 := by
      dsimp [x]; gcongr <;> linarith [zl hz]
    have z := Finset.sum_le_sum bd
    simp only [Finset.sum_const,nsmul_eq_mul] at z
    have sm : (S.card:ℚ)≤24999 := by exact_mod_cast (show S.card≤24999 by omega)
    linarith
  have eq : (∏ z∈S,(z:ℚ)/(z-1)) = ∏ z∈S, (1+x z) := by
    apply Finset.prod_congr rfl; intro z hz
    dsimp [x]; field_simp [show (z:ℚ)-1≠0 by linarith [zl hz]] <;> ring
  rw [eq]
  have pd : 0 ≤ ∏ z∈S, (1+x z) := Finset.prod_nonneg fun _ hz => by linarith [xn _ hz]
  have bound := one_sub_sum_mul_prod_le S x xn
  nlinarith only [bound,mul_nonneg pd (sub_nonneg.mpr xs)]

theorem card_at_member {S : Finset ℕ} {z : ℕ} (hz : z ∈ S)
    (admissible : ∀ p ∈ S, S.card + 3 ≤ p)
    (budget : (∏ p ∈ S, ((p:ℚ)+1)/((p:ℚ)-2-S.card)) ≤ 2101/2097) :
    2101*S.card + 6299 ≤ 4*z := by
  let f := fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-2-S.card)
  have den (p : ℕ) (hp : p ∈ S) : 0 < (p:ℚ)-2-S.card := by
    have hh : (S.card:ℚ)+3 ≤ p := by exact_mod_cast admissible p hp
    linarith
  have unit (p : ℕ) (hp : p ∈ S) : 1 ≤ f p := by
    apply (one_le_div (den p hp)).mpr
    have hs : (0:ℚ) ≤ S.card := Nat.cast_nonneg _
    linarith
  have one : ({z} : Finset ℕ) ⊆ S := Finset.singleton_subset_iff.mpr hz
  have part := Finset.prod_le_prod_of_subset_of_one_le (f:=f) one
    (fun p hp => zero_le_one.trans (unit p (one hp))) (fun p hp _ => unit p hp)
  rw [Finset.prod_singleton] at part
  have rel : f z ≤ (2101:ℚ)/2097 := part.trans budget
  have mul := (div_le_div_iff₀ (den z hz) (by norm_num : (0:ℚ)<2097)).mp rel
  exact_mod_cast (by linarith : 2101*(S.card:ℚ)+6299 ≤ 4*z)

/-- The supplier-forest estimate of @computerfreak97 (note 201774). -/
theorem forestLeafBound (P I : Finset ℕ) (sub : I⊆P) (g : ℕ→ℕ)
    (members : ∀p∈P,2≤p) (child : ∀p∈I,g p∈P) (inj : Set.InjOn g I)
    (twice : ∀p∈I,2*g p≤p+1) {b : ℚ} (mass : ∑p∈P\I,2/((p:ℚ)+1)≤b) (small : b<1) :
    (∏p∈P,((p:ℚ)+1)/p)*(1-b)≤1 := by
  let wt (p : ℕ) : ℚ := ((p:ℚ)+1)/p
  let pot (p : ℕ) : ℚ := (p:ℚ)/((p:ℚ)-1)
  let cap (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)
  let charge (p : ℕ) : ℚ := 2/((p:ℚ)+1)

  have wtPot {p : ℕ} (hp : 2 ≤ p) : wt p*pot p=cap p := by
    have pos : (0:ℚ)<p := by exact_mod_cast (show 0<p by omega)
    simp only [wt,pot,cap]
    field_simp
  have supplierStep {c p : ℕ} (hc : 2 ≤ c) (sup : 2*c≤p+1) : cap p≤pot c := by
    have hh : 2 ≤ p := by omega
    have pc : (1:ℚ)<c := by exact_mod_cast (show 1<c by omega)
    have pp : (1:ℚ)<p := by exact_mod_cast (show 1<p by omega)
    have h : 2*(c:ℚ)≤(p:ℚ)+1 := by exact_mod_cast sup
    apply (div_le_div_iff₀ (by linarith : 0<(p:ℚ)-1) (by linarith : 0<(c:ℚ)-1)).mpr
    nlinarith
  have oneLePot {p : ℕ} (hp : 2≤p) : 1≤pot p := by
    have pp : (1:ℚ)<p := by exact_mod_cast (show 1<p by omega)
    exact (le_div_iff₀ (by linarith : 0<(p:ℚ)-1)).mpr (by linarith)
  have capNonnegative {p : ℕ} (hp : 2≤p) : 0≤cap p := by
    have pp : (1:ℚ)<p := by exact_mod_cast (show 1<p by omega)
    unfold cap
    exact div_nonneg (by positivity) (by linarith)
  have forestBound (P I : Finset ℕ) (sub : I⊆P) (g : ℕ→ℕ)
      (members : ∀p∈P,2≤p) (child : ∀p∈I,g p∈P) (inj : Set.InjOn g I)
      (twice : ∀p∈I,2*g p≤p+1) :
      ∏p∈P,wt p ≤ ∏p∈P\I,cap p := by
    classical
    have eq : ∏p∈P,wt p*pot p = (∏p∈P,wt p)*(∏p∈P,pot p) := Finset.prod_mul_distrib
    have subProd : ∏p∈I,pot (g p) ≤ ∏p∈P,pot p := by
      rw [←Finset.prod_image inj]
      apply Finset.prod_le_prod_of_subset_of_one_le
      · intro x hx
        obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
        exact child p hp
      · intro x hx
        obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
        exact (oneLePot (members _ (child p hp))).trans' zero_le_one
      · intro p hp _
        exact oneLePot (members p hp)
    have up : ∏p∈I,cap p ≤ ∏p∈I,pot (g p) := Finset.prod_le_prod
      (fun p hp=>capNonnegative (members p (sub hp))) (fun p hp=>supplierStep (members _ (child p hp)) (twice p hp))
    have tpos : 0<∏p∈P,pot p := Finset.prod_pos (fun p hp=>zero_lt_one.trans_le (oneLePot (members p hp)))
    have lpos : 0≤∏p∈P\I,cap p := Finset.prod_nonneg (fun p hp=>capNonnegative (members _ (Finset.mem_sdiff.mp hp).1))
    apply (mul_le_mul_iff_left₀ tpos).mp
    calc
      _ = ∏p∈P,cap p := by rw [←eq];exact Finset.prod_congr rfl (fun p hp=>wtPot (members p hp))
      _ = (∏p∈P\I,cap p)*(∏p∈I,cap p) := (Finset.prod_sdiff sub).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (up.trans subProd) lpos

  have complementProduct (T : Finset ℕ) (v : ℕ→ℚ)
      (nn : ∀x∈T,0≤v x) (ub : ∀x∈T,v x≤1) :
      1-∑x∈T,v x≤∏x∈T,(1-v x) := by
    classical
    induction T using Finset.induction_on with
    | empty => simp
    | @insert x T hx ih =>
      have cond := ih (fun i hi=>nn i (Finset.mem_insert_of_mem hi)) (fun i hi=>ub i (Finset.mem_insert_of_mem hi))
      have u := ub x (Finset.mem_insert_self ..)
      have n := nn x (Finset.mem_insert_self ..)
      have sum := Finset.sum_nonneg (s:=T) (fun i hi=>nn i (Finset.mem_insert_of_mem hi))
      have bound := mul_le_mul_of_nonneg_left cond (sub_nonneg.mpr u)
      rw [Finset.sum_insert hx,Finset.prod_insert hx]
      nlinarith [mul_nonneg n sum]

  have leafBound (P I : Finset ℕ) (sub : I⊆P) (g : ℕ→ℕ)
      (members : ∀p∈P,2≤p) (child : ∀p∈I,g p∈P) (inj : Set.InjOn g I)
      (twice : ∀p∈I,2*g p≤p+1) {b : ℚ} (mass : ∑p∈P\I,charge p≤b) (small : b<1) :
      (∏p∈P,wt p)*(1-b)≤1 := by
    let T:=P\I
    have hin {p} (hp : p∈T) : 2≤p := members p (Finset.mem_sdiff.mp hp).1
    have low (p) (hp:p∈T) : 0≤charge p := by unfold charge;positivity
    have high (p) (hp:p∈T) : charge p≤1 := by
      have pp : (2:ℚ)≤p := by exact_mod_cast hin hp
      exact (div_le_one (by positivity : 0<(p:ℚ)+1)).mpr (by linarith)
    have inv (p) (hp:p∈T) : cap p*(1-charge p)=1 := by
      have pp : (2:ℚ)≤p := by exact_mod_cast hin hp
      unfold cap charge
      field_simp [show (p:ℚ)-1≠0 by linarith,show (p:ℚ)+1≠0 by linarith]
      ring
    have denom := complementProduct T charge low high
    have hleft : 1-b≤∏p∈T,(1-charge p) := by change (∑p∈T,charge p)≤b at mass;linarith
    have cp : 0≤∏p∈T,cap p := Finset.prod_nonneg (fun p hp=>capNonnegative (hin hp))
    calc
      _ ≤ (∏p∈T,cap p)*(1-b) := mul_le_mul_of_nonneg_right (forestBound P I sub g members child inj twice) (by linarith)
      _ ≤ (∏p∈T,cap p)*(∏p∈T,(1-charge p)) := mul_le_mul_of_nonneg_left hleft cp
      _ = 1 := by rw [←Finset.prod_mul_distrib];exact Finset.prod_eq_one inv

  exact leafBound P I sub g members child inj twice mass small



/-- Remove the dyadic terms below the cutoff from the smooth reciprocal sum. -/
theorem smoothLeaf (H S : Finset ℕ) (sp : ∀r∈S,r.Prime) (n2 : 2∉S)
    (large : ∀p∈H, 100000000<p)
    (pure : ∀p∈H, ∀r:ℕ, r.Prime → r≠2 → r∣p+1 → r∈S) :
    (∑p∈H,2/((p:ℚ)+1)) ≤ 4*((∏r∈S,(r:ℚ)/(r-1))-1)+2/67108864 := by
  let D := (Finset.range 27).image (fun j => (2:ℕ)^j)
  let V := H.image Nat.succ
  have dis : Disjoint D V := by
    apply Finset.disjoint_left.mpr
    intro k hk hv
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨j,hj,h⟩ := Finset.mem_image.mp hk
    have b : j≤26 := by have := Finset.mem_range.mp hj; omega
    have le := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) b
    have l := large p hp
    norm_num at le
    omega
  have sum := smooth_recip (insert 2 S) (fun r hr => by rcases Finset.mem_insert.mp hr with rfl|h; exact Nat.prime_two; exact sp r h) (D∪V) (by
    intro u hu
    rcases Finset.mem_union.mp hu with d|v
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp d
      refine ⟨pow_ne_zero _ (by decide),?_⟩
      intro r pr dv
      have e := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow dv)
      exact Finset.mem_insert.mpr (Or.inl e)
    · obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp v
      refine ⟨Nat.succ_ne_zero _,?_⟩
      intro r pr dv
      by_cases eq : r=2
      · exact Finset.mem_insert.mpr (Or.inl eq)
      exact Finset.mem_insert_of_mem (pure p hp r pr eq dv))
  rw [Finset.sum_union dis,Finset.prod_insert n2] at sum
  have first : (∑u∈D,1/(u:ℚ))=2-1/67108864 := by dsimp only [D]; decide +kernel
  have second : (∑u∈V,1/(u:ℚ))=∑p∈H,1/((p:ℚ)+1) := by
    dsimp only [V]
    rw [Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
    simp
  have twice : (∑p∈H,2/((p:ℚ)+1)) = 2*∑p∈H,1/((p:ℚ)+1) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [first,second] at sum
  norm_num only [Nat.cast_ofNat,show (2:ℚ)-1=1 by norm_num,div_one] at sum
  rw [twice]
  linarith
theorem forestTail (P F S : Finset ℕ) {count : ℕ} (sp : ∀r∈S,r.Prime) (n2 : 2∉S)
    (data : ∀p∈P, p.Prime ∧ p≠2 ∧ 100000000<p) (fcard : F.card ≤ count)
    (cover : ∀p∈P, ∀ r : ℕ, r.Prime → r≠2 → r∣p+1 → r∈S ∨ r∈P∪F)
    (unique : ∀p∈P, ∀q∈P, ∀r∈P∪F, r∣p+1 → r∣q+1 → p=q)
    {b : ℚ} (budget : 2*(count:ℚ)/100000001 +
      4*((∏r∈S,(r:ℚ)/(r-1))-1)+2/67108864 ≤ b) (small : b<1) :
    (∏p∈P, (1+1/(p:ℚ)))*(1-b)≤1 := by
  classical
  let child (A : Finset ℕ) (p : ℕ) : Prop := ∃r∈A, r∣p+1
  let pick (A : Finset ℕ) (p : ℕ) := if h : child A p then h.choose else 0
  have spec {A : Finset ℕ} {p : ℕ} (h : child A p) : pick A p∈A ∧ pick A p∣p+1 := by
    dsimp only [pick]; rw [dif_pos h]; exact h.choose_spec
  have inject {A T : Finset ℕ} (hA : A⊆P∪F) (hT : T⊆P) (hc : ∀p∈T,child A p) :
      Set.InjOn (pick A) T := by
    intro p hp q hq he
    have cp := spec (hc p hp)
    have cq := spec (hc q hq)
    exact unique p (hT hp) q (hT hq) _ (hA cp.1) cp.2 (he ▸ cq.2)
  let I := P.filter (child P)
  let L := P \ I
  let K := L.filter (child F)
  let H := L \ K
  have sI : I⊆P := Finset.filter_subset _ _
  have sL : L⊆P := Finset.sdiff_subset
  have sK : K⊆L := Finset.filter_subset _ _
  have sH : H⊆L := Finset.sdiff_subset
  have ic (p : ℕ) (hp : p∈I) : child P p := (Finset.mem_filter.mp hp).2
  have kc (p : ℕ) (hp : p∈K) : child F p := (Finset.mem_filter.mp hp).2
  have kcard := (Finset.card_le_card_of_injOn (pick F) (fun p hp => (spec (kc p hp)).1)
    (inject Finset.subset_union_right (sK.trans sL) kc)).trans fcard
  have kcharge : (∑p∈K,2/((p:ℚ)+1)) ≤ 2*(count:ℚ)/100000001 := by
    have per (p : ℕ) (hp : p∈K) : (2:ℚ)/(p+1) ≤ 2/100000001 := by
      have h : (100000000:ℚ) < p := by exact_mod_cast (data p (sL (sK hp))).2.2
      exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
    calc
      _ ≤ ∑ _p∈K, (2:ℚ)/100000001 := Finset.sum_le_sum per
      _ = (K.card:ℚ)*(2/100000001) := by simp
      _ ≤ (count:ℚ)*(2/100000001) := mul_le_mul_of_nonneg_right (by exact_mod_cast kcard) (by positivity)
      _ = _ := by ring
  have far {p : ℕ} (hp : p∈H) : p∈P := sL (sH hp)
  have pure (p : ℕ) (hp : p∈H) (r : ℕ) (hr : r.Prime) (r2 : r≠2) (d : r∣p+1) :
      r∈S := by
    obtain ⟨hpL,nK⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpP,nI⟩ := Finset.mem_sdiff.mp hpL
    rcases cover p hpP r hr r2 d with h|h
    · exact h
    rcases Finset.mem_union.mp h with h|h
    · exact (nI (Finset.mem_filter.mpr ⟨hpP,r,h,d⟩)).elim
    · exact (nK (Finset.mem_filter.mpr ⟨hpL,r,h,d⟩)).elim
  have charge := smoothLeaf H S sp n2 (fun p hp => (data p (far hp)).2.2) pure
  have total : (∑p∈L,2/((p:ℚ)+1)) ≤ b := by
    have split : (∑p∈H,2/((p:ℚ)+1)) + (∑p∈K,2/((p:ℚ)+1)) = ∑p∈L,2/((p:ℚ)+1) := Finset.sum_sdiff sK
    rw [←split]
    linarith only [charge,kcharge,budget]
  have forest := forestLeafBound P I sI (pick P) (fun p hp => (data p hp).1.two_le)
    (fun p hp => (spec (ic p hp)).1) (inject Finset.subset_union_left sI ic)
    (fun p hp =>
      let ch := spec (ic p hp)
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1.two_mul_le (data _ ch.1).1 (data _ ch.1).2.1
        (data p (sI hp)).1 (data p (sI hp)).2.1 ch.2) total small
  have weq : (∏p∈P,(1+1/(p:ℚ))) = ∏p∈P,((p:ℚ)+1)/p := by
    apply Finset.prod_congr rfl
    intro p hp
    have nz : (p:ℚ)≠0 := by exact_mod_cast (data p hp).1.ne_zero
    field_simp
  rwa [weq]

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)
theorem core_value : (∏p∈({3,5,7,19,31,223,607,3967,7933,19423}:Finset ℕ),(1+1/(p:ℚ))) = 68719476736/34360432957 := by norm_num [Finset.prod_insert]
set_option maxRecDepth 5000 in
theorem coreData : ∀ p∈({3,5,7,19,31,223,607,3967,7933,19423}:Finset ℕ), Nat.Prime p ∧ p≠2 ∧ p<25000 := by
  intro p hp
  simp only [ Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
set_option maxRecDepth 5000 in
private theorem live_in : ({223,7933,19423}:Finset ℕ)⊆({3,5,7,19,31,223,607,3967,7933,19423}:Finset ℕ) := by decide
set_option maxRecDepth 5000 in
private theorem spent : ∀ r∈({3,5,7,19,31,223,607,3967,7933,19423}:Finset ℕ), r∉({223,7933,19423}:Finset ℕ) → ∃ p ∈ ({3,5,7,19,31,223,607,3967,7933,19423}:Finset ℕ), r∣p+1 := by
  intro r hr h
  simp only [Finset.mem_insert,Finset.mem_singleton] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first
    | exact (h (by decide)).elim
    | exact ⟨5,by decide,by decide⟩
    | exact ⟨19,by decide,by decide⟩
    | exact ⟨223,by decide,by decide⟩
    | exact ⟨607,by decide,by decide⟩
    | exact ⟨3967,by decide,by decide⟩
    | exact ⟨19423,by decide,by decide⟩
    | exact ⟨7933,by decide,by decide⟩

/- Extract the exact rational balance used by the path argument, as in #43304. -/
set_option maxRecDepth 5000 in
theorem exact_balance {a K K' : ℕ} {P : Finset ℕ} (hK : 0<K)
    (hpos : ∀p∈P,0<p)
    (E : (2 ^ a + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * K * ∏ p ∈ P, p) :
    (1+1/(2:ℚ)^a)*((K':ℚ)/K)*(∏p∈P,(1+1/(p:ℚ)))=2 := by
  have hKq : (0:ℚ)<K := by exact_mod_cast hK
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ a + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
      2 ^ (a + 1) * K * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ a := by positivity
  rw [e]
  field_simp
  rw [pow_succ] at hcast
  linarith


set_option maxHeartbeats 1200000 in
theorem excluded {a K K' : ℕ} {P S : Finset ℕ}
    (sp : ∀r∈S,r.Prime) (n2 : 2∉S)
    (hp : ∀p∈P,p.Prime ∧ p≠2) (outside : ∀{r}, r∈P → r∉S)
    (hK : ∀r:ℕ,r.Prime → r∣K → r∈S) (hKK : K≤K')
    (hKr : (K':ℚ)/K ≤ ∏ z∈S, (1+1/(z:ℚ)^2))
    (ha : 48≤a) (hcore : ({3,5,7,19,31,223,607,3967,7933,19423}:Finset ℕ)⊆P) (gap : ∀p∈P,p<49468 → p∈({3,5,7,19,31,223,607,3967,7933,19423}:Finset ℕ))
    (E : (2^a+1)*K'*(∏p∈P,(p+1))=2^(a+1)*K*(∏p∈P,p))
    (far : ∀r∈S, 100000001<r)
    (euler : (∏r∈S,(r:ℚ)/(r-1)) ≤ 1+1/12500000) : False := by
  classical
  let smallCore := ({3,5,7,19,31,223,607,3967,7933,19423}:Finset ℕ)
  let slots := ({223,7933,19423}:Finset ℕ)
  let T : ℕ := 100000000
  let ratio (A : Finset ℕ) := ∏p∈A,(1+1/(p:ℚ))
  obtain ⟨closure,_,unique,_,_,square,_,_⟩ := facts hp hK E
  let X := (P\smallCore).filter (·≤T)
  let H := P.filter (T<·)
  have xm {p} (h : p∈X) : p∈P ∧ p∉smallCore ∧ p≤T := by
    obtain ⟨s,b⟩ := Finset.mem_filter.mp h
    exact ⟨(Finset.mem_sdiff.mp s).1,(Finset.mem_sdiff.mp s).2,b⟩
  have xb {p} (h : p∈P) (f : p∉smallCore) (b : p≤T) : p∈X :=
    Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨h,f⟩,b⟩
  have hm {p} (h : p∈H) : p∈P ∧ T<p := Finset.mem_filter.mp h
  have all {p} (h : p∈P) : p∈H ∨ p∈smallCore ∨ p∈X := by
    by_cases b : T<p
    · exact Or.inl (Finset.mem_filter.mpr ⟨h,b⟩)
    by_cases c : p∈smallCore
    · exact Or.inr (Or.inl c)
    · exact Or.inr (Or.inr (xb h c (by omega)))
  have pool {p} (h : p∈slots∪X) : p∈P := by
    rcases Finset.mem_union.mp h with h|h
    · exact hcore (live_in h)
    · exact (xm h).1
  have one {p q r} (pP : p∈P) (qP : q∈P) (rP : r∈P) (d : r∣p+1) (e : r∣q+1) : p=q :=
    unique r (hp r rP).1 (hp r rP).2 (outside rP) p pP q qP d e
  have slots_if {p r} (pP : p∈P) (nc : p∉smallCore) (hr : r∈smallCore) (hd : r∣p+1) : r∈slots := by
    by_contra h
    obtain ⟨q,hq,e⟩ := spent r hr h
    exact nc ((one pP (hcore hq) (hcore hr) hd e) ▸ hq)
  have xdata (p : ℕ) (h : p∈X) : p.Prime ∧ 49468≤p ∧ p≤T ∧ p%3=1 := by
    obtain ⟨pP,nc,le⟩ := xm h
    have hi : 49468≤p := by by_contra! lh; exact nc (gap p pP lh)
    have nd : ¬3∣p := by
      intro d
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (hp p pP).1).mp d
      omega
    have ns : ¬3∣p+1 := by
      intro d
      have e := one pP (hcore (by decide : 5∈smallCore)) (hcore (by decide : 3∈smallCore)) d (by decide)
      omega
    exact ⟨(hp p pP).1,hi,le,by omega⟩
  have lsrc (p : ℕ) (h : p∈X) (r : ℕ) (pr : r.Prime) (r2 : r≠2) (d : r∣p+1) : r∈slots ∨ r∈X := by
    have le := Nat.le_of_dvd (Nat.succ_pos _) d
    have high := (xm h).2.2
    have ordinary : r∉S := fun hr => by have := far r hr; dsimp only [T] at high; omega
    have rp := closure r pr r2 ordinary p (xm h).1 d
    have rt : r≤T := by
      have ep := (hp p (xm h).1).1.odd_of_ne_two (hp p (xm h).1).2
      obtain ⟨i,hi⟩ := ep
      obtain ⟨j,hj⟩ := pr.odd_of_ne_two r2
      omega
    by_cases c : r∈smallCore
    · exact Or.inl (slots_if (xm h).1 (xm h).2.1 c d)
    · exact Or.inr (xb rp c rt)
  have lsq (p : ℕ) (h : p∈X) (r : ℕ) (pr : r.Prime) (r2 : r≠2) : ¬r^2∣p+1 := by
    intro sq
    have d := (dvd_pow_self r (by decide : 2≠0)).trans sq
    have le := Nat.le_of_dvd (Nat.succ_pos _) d
    have high := (xm h).2.2
    have ordinary : r∉S := fun hr => by have := far r hr; dsimp only [T] at high; omega
    exact square r pr r2 ordinary p (xm h).1 (by simpa [pow_two] using sq)
  have lu (p : ℕ) (pX : p∈X) (q : ℕ) (qX : q∈X) (r : ℕ) (rf : r∈slots∪X) := one (xm pX).1 (xm qX).1 (pool rf)
  have parts : P = (smallCore∪X)∪H := by
    ext p
    simp only [Finset.mem_union]
    constructor
    · intro hp'
      rcases all hp' with h|h|h <;> tauto
    · rintro ((h|h)|h)
      · exact hcore h
      · exact (xm h).1
      · exact (hm h).1
  have dis : Disjoint smallCore X := Finset.disjoint_left.mpr (fun _ h x => (xm x).2.1 h)
  have dis2 : Disjoint (smallCore∪X) H := by
    apply Finset.disjoint_left.mpr
    intro p lh bh
    have big := (hm bh).2
    rcases Finset.mem_union.mp lh with c|x
    · have := (coreData p c).2.2; unfold T at big; omega
    · exact (Nat.not_lt_of_ge (xm x).2.2) big
  have rparts : ratio P = ratio smallCore*ratio X*ratio H := by
    conv_lhs => rw [parts]
    simp only [ratio,Finset.prod_union dis2,Finset.prod_union dis]
  have kp : 0<K := by
    by_contra! hz
    obtain rfl : K=0 := by omega
    have imp := hK 2 Nat.prime_two (dvd_zero _)
    exact n2 imp
  have eq := exact_balance kp (fun p h => (hp p h).1.pos) E
  change (1+1/(2:ℚ)^a)*((K':ℚ)/K)*ratio P=2 at eq
  rw [rparts,show ratio smallCore=68719476736/34360432957 from core_value] at eq
  have kqp : (0:ℚ)<K := by exact_mod_cast kp
  have kr1 : (1:ℚ)≤K'/ (K:ℚ) := (one_le_div kqp).mpr (by exact_mod_cast hKK)
  have bin1 : (1:ℚ)≤1+1/(2:ℚ)^a := le_add_of_nonneg_right (by positivity)
  have hh1 : 1≤ratio H := Finset.one_le_prod (fun p _ => le_add_of_nonneg_right (by positivity))
  have nn : 0≤ratio X := Finset.prod_nonneg (fun p _ => by positivity)
  have lownn : (0:ℚ)≤(68719476736/34360432957)*ratio X := by positivity
  have least : (68719476736/34360432957:ℚ)*ratio X ≤ 2 := by
    rw [←eq]
    calc
      _ ≤ (68719476736/34360432957:ℚ)*ratio X*ratio H := le_mul_of_one_le_right lownn hh1
      _ ≤ _ := le_mul_of_one_le_left (mul_nonneg lownn (by linarith)) (one_le_mul_of_one_le_of_one_le bin1 kr1)
  have sub := catalogue xdata lsrc lsq
  have mlow := windowGap sub lsrc lu least
  have xc : X.card≤13 := (Finset.card_le_card (show X⊆([63463,131071,155383,524287,1015423,1048573,4194271,8123383,8662657,16777183,17325313,33554167,67108351]:List ℕ).toFinset from
    fun _ h => List.mem_toFinset.mpr (sub _ h))).trans (by decide)
  have totalCard : (smallCore∪X).card≤23 := by
    have low : smallCore.card=10 := by dsimp only [smallCore]; decide
    have := Finset.card_union_le smallCore X
    omega
  have hi := forestTail H (smallCore∪X) S (count:=23) sp n2 (fun p ph => ⟨(hp p (hm ph).1).1,(hp p (hm ph).1).2,(hm ph).2⟩) totalCard (by
    intro p ph r pr r2 dvd
    by_cases rs : r∈S
    · exact Or.inl rs
    rcases all (closure r pr r2 rs p (hm ph).1 dvd) with h|h|h
    · exact Or.inr (Finset.mem_union_left _ h)
    · exact Or.inr (Finset.mem_union_right _ (Finset.mem_union_left _ h))
    · exact Or.inr (Finset.mem_union_right _ (Finset.mem_union_right _ h))) (by
    intro p ph q qh r rh
    apply one (hm ph).1 (hm qh).1
    rcases Finset.mem_union.mp rh with h|h
    · exact (hm h).1
    rcases Finset.mem_union.mp h with h|h
    · exact hcore h
    · exact (xm h).1) (b:=(9:ℚ)/10000000) (by linarith only [euler]) (by norm_num)
  have rh : ratio H≤1/(1-9/10000000) := (le_div_iff₀ (by norm_num)).mpr hi
  have kr : (K':ℚ)/K ≤ 1+1/12500000 := by
    apply hKr.trans ((Finset.prod_le_prod (fun r _ => by positivity) ?_).trans euler)
    intro r hr
    have z : (100000001:ℚ)<r := by exact_mod_cast far r hr
    apply (le_div_iff₀ (by linarith : 0<(r:ℚ)-1)).mpr
    have zsq : (0:ℚ)<(r:ℚ)^2 := by positivity
    field_simp
    nlinarith [sq_nonneg ((r:ℚ)-1)]
  have bp : (1:ℚ)+1/(2:ℚ)^a ≤ 1+1/(2:ℚ)^48 := by gcongr <;> norm_num
  have scale := (le_div_iff₀ (by norm_num)).mp mlow
  have lowpos : 0 < (68719476736/34360432957:ℚ)*ratio X := by
    have : 0<ratio X := Finset.prod_pos fun _ _ => by positivity
    positivity
  have htail : ((1+1/(2:ℚ)^a)*((K':ℚ)/K))*ratio H < 1+7/5000000 := by
    calc _ ≤ ((1+1/(2:ℚ)^48)*(1+1/12500000))*(1/(1-9/10000000)) :=
          mul_le_mul (mul_le_mul bp kr (by positivity) (by positivity)) rh (by linarith) (by norm_num)
         _ < _ := by norm_num
  have bad := mul_lt_mul_of_pos_right htail lowpos
  change _ ≤ _ at scale
  linarith only [eq,bad,scale]

/-- The minimum repeated odd prime and the number of distinct repeated odd primes
    both range over explicit finite sets. -/
theorem smallSupport {S : Finset ℕ} (adm : ∀z∈S, S.card+3≤z)
    (thin : (∏z∈S, ((z:ℚ)+1)/(z-2-(S.card:ℚ))) ≤ 2101/2097)
    (excl : (∀r∈S,100000001<r) → (∏r∈S,(r:ℚ)/(r-1)) ≤ 1+1/12500000 → False) :
    ∃ z∈S, z≤1000000000000 ∧ (∀r∈S,z≤r) ∧ S.card≤190382 ∧ (100000001<z → S.card<25000) := by
  classical
  have split : (∃z∈S,z≤100000001) ∨ (S.card<25000 ∧ ∃z∈S,z≤1000000000000) := by
    by_cases near : ∃z∈S,z≤100000001
    · exact Or.inl near
    have far : ∀r∈S,100000001<r := fun r hr => Nat.lt_of_not_ge (fun le => near ⟨r,hr,le⟩)
    have few : S.card<25000 := by
      by_contra! large
      have e := rankEuler adm thin
      apply excl far (e.trans ?_)
      have h : (25000:ℚ)≤S.card := by exact_mod_cast large
      apply add_le_add_right
      apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
      linarith
    right
    refine ⟨few,?_⟩
    by_contra! all
    exact excl far (sparseEuler few all)
  have witness : ∃z∈S,z≤1000000000000 := by
    rcases split with ⟨z,hz,le⟩|⟨_,h⟩
    · exact ⟨z,hz,by omega⟩
    · exact h
  obtain ⟨w,hw,le⟩ := witness
  let z := S.min' ⟨w,hw⟩
  have hz : z∈S := S.min'_mem _
  have least : ∀r∈S,z≤r := fun r hr => S.min'_le r hr
  refine ⟨z,hz,(least w hw).trans le,least,?_,?_⟩
  · rcases split with ⟨v,hv,cap⟩|⟨few,_⟩
    · have := card_at_member hv adm thin
      omega
    · omega
  · intro large
    rcases split with ⟨v,hv,cap⟩|⟨few,_⟩
    · have := least v hv
      omega
    · exact few

theorem kernelSupport {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (adm : ∀p∈S,S.card+3≤p)
    (thin : (∏z∈S, ((z:ℚ)+1)/(z-2-(S.card:ℚ))) ≤ 2101/2097)
    (low : ∀z∈S,25000≤z)
    (h3 : 3∣n) (h5 : 5∣n) (h7 : 7∣n) (h19 : 19∣n) (h31 : 31∣n) (h223 : 223∣n)
    (h607 : 607∣n) (h3967 : 3967∣n) (h7933 : 7933∣n) (h19423 : 19423∣n) (ha : 48≤padicValNat 2 n)
    (gap : ∀ q : ℕ, q.Prime → q∣n → ¬q^2∣n → q<49468 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨
      q=31 ∨ q=223 ∨ q=607 ∨ q=3967 ∨ q=7933 ∨ q=19423) :
    ∃ z∈S, z≤1000000000000 ∧ (∀r∈S,z≤r) ∧ S.card≤190382 ∧ (100000001<z → S.card<25000) := by
  let smallCore := ({3,5,7,19,31,223,607,3967,7933,19423}:Finset ℕ)
  have h2 : 2∣n := dvd_of_one_le_padicValNat (le_trans (by decide) ha)
  obtain ⟨K,K',P,hp,hK,hKK,hKr,E,hm⟩ := setup7 hn hS h2
  have known : ∀p∈smallCore,p∣n := by
    intro p ph
    simp only [smallCore,Finset.mem_insert,Finset.mem_singleton] at ph
    rcases ph with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h3
    · exact h5
    · exact h7
    · exact h19
    · exact h31
    · exact h223
    · exact h607
    · exact h3967
    · exact h7933
    · exact h19423
  have g : ∀p∈P,p<49468 → p∈smallCore := by
    intro p ph lt
    obtain ⟨ppr,p2,pd,pS⟩ := (hm p).mp ph
    have ns : ¬p^2∣n := fun d => pS ((hS p).mpr ⟨ppr,p2,d⟩)
    have x := gap p ppr pd ns lt
    simp only [smallCore,Finset.mem_insert,Finset.mem_singleton]
    exact x.resolve_left p2

  have members : smallCore⊆P := by
    intro p hp
    obtain ⟨pr,p2,lt⟩ := coreData p hp
    exact (hm p).mpr ⟨pr,p2,known p hp,fun h => (not_le_of_gt lt) (low p h)⟩
  apply smallSupport adm thin
  exact excluded (fun r hr => ((hS r).mp hr).1) (fun h => ((hS 2).mp h).2.1 rfl)
    hp (fun ph => ((hm _).mp ph).2.2.2) hK hKK hKr ha members g E

end ThinKernel

/-- Count Mersenne endpoints for a fixed least repeated prime and a fixed number
of repeated primes. -/
def H1 : Prop :=
  ∀ pivot : Fin 1000000000001, ∀ rank : Fin 190383, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 49468 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 7933 ∨ q = 19423) →
    (pivot:ℕ)∈S → (∀r∈S, (pivot:ℕ)≤r) → S.card=(rank:ℕ) →
    (100000001<(pivot:ℕ) → (rank:ℕ)<25000) →
    (n.primeFactors.filter (fun p => 49468 ≤ p ∧ n.factorization p = 1 ∧ p < (padicValNat 2 n + 2)^2 ∧ (∀q∈(p+1).primeFactors, q=2))).card ≤ A

/-- Bound the number of terminal successors divisible by one specified repeated
prime, uniformly in that prime, with the same fixed parameters. -/
def H2 : Prop :=
  ∀ pivot : Fin 1000000000001, ∀ rank : Fin 190383, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 49468 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 7933 ∨ q = 19423) →
    (pivot:ℕ)∈S → (∀r∈S, (pivot:ℕ)≤r) → S.card=(rank:ℕ) →
    (100000001<(pivot:ℕ) → (rank:ℕ)<25000) →
    ∀r∈S, (n.primeFactors.filter (fun p => 49468 ≤ p ∧ n.factorization p = 1 ∧ p < (padicValNat 2 n + 2)^2 ∧ ¬ (∃ q ∈ (p + 1).primeFactors, q ≠ 2 ∧ q ∉ S) ∧ r∣p+1)).card ≤ A

theorem finitePairBound {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℕ) :
    ∃ G : ℕ, ∀ z m, f z m ≤ G := by
  classical
  refine ⟨Finset.univ.sup (fun z => Finset.univ.sup (f z)),?_⟩
  intro z m
  exact (Finset.le_sup (f:=f z) (Finset.mem_univ m)).trans
    (Finset.le_sup (f:=fun z => Finset.univ.sup (f z)) (Finset.mem_univ z))

set_option maxHeartbeats 400000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R3.H1 := by
  intro h₁ h₂
  choose B hB using h₁
  choose C hC using h₂
  let cap (z : Fin 1000000000001) (m : Fin 190383) := B z m+(m:ℕ)*C z m
  obtain ⟨G,hG⟩ := finitePairBound cap
  refine ⟨G,?_⟩
  intro n hn hns S hs hadm hprod h4 h3 h5 h7 h19 hN h16 hmod h31 h223 h607 h3967 ha hthin hl h8191 h7933 h19423 gap
  obtain ⟨v,hv,ub,least,rc,far⟩ := ThinKernel.kernelSupport hn hs (fun z hz => (hadm z hz).2)
    hprod hl h3 h5 h7 h19 h31 h223 h607 h3967 h7933 h19423 ha gap
  let z : Fin 1000000000001 := ⟨v,Nat.lt_succ_of_le ub⟩
  let m : Fin 190383 := ⟨S.card,Nat.lt_succ_of_le rc⟩
  have bb := hB z m n hn hns S hs hadm hprod h4 h3 h5 h7 h19 hN h16 hmod h31 h223 h607 h3967 ha hthin hl h8191 h7933 h19423 gap hv least rfl far
  have cc := hC z m n hn hns S hs hadm hprod h4 h3 h5 h7 h19 hN h16 hmod h31 h223 h607 h3967 ha hthin hl h8191 h7933 h19423 gap hv least rfl far
  let U := n.primeFactors.filter (fun p => 49468 ≤ p ∧ n.factorization p = 1 ∧ p < (padicValNat 2 n + 2)^2 ∧ ¬ (∃ q ∈ (p + 1).primeFactors, q ≠ 2 ∧ q ∉ S))
  let M := n.primeFactors.filter (fun p => 49468 ≤ p ∧ n.factorization p = 1 ∧ p < (padicValNat 2 n + 2)^2 ∧ (∀q∈(p+1).primeFactors, q=2))
  let F (r : ℕ) := n.primeFactors.filter (fun p => 49468 ≤ p ∧ n.factorization p = 1 ∧ p < (padicValNat 2 n + 2)^2 ∧ ¬ (∃ q ∈ (p + 1).primeFactors, q ≠ 2 ∧ q ∉ S) ∧ r∣p+1)
  have sub : U ⊆ M ∪ S.biUnion F := by
    intro p hp
    obtain ⟨pn,lo,one,cut,t⟩ := Finset.mem_filter.mp hp
    by_cases dy : ∀q∈(p+1).primeFactors,q=2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨pn,lo,one,cut,dy⟩)
    push Not at dy
    obtain ⟨r,hr,r2⟩ := dy
    have rs : r∈S := by by_contra ns; exact t ⟨r,hr,r2,ns⟩
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r,rs,Finset.mem_filter.mpr
      ⟨pn,lo,one,cut,t,Nat.dvd_of_mem_primeFactors hr⟩⟩)
  have fibers : (S.biUnion F).card ≤ S.card*C z m := by
    calc _ ≤ ∑r∈S,(F r).card := Finset.card_biUnion_le
         _ ≤ ∑_r∈S,C z m := Finset.sum_le_sum cc
         _ = _ := by simp
  change U.card≤_
  calc U.card ≤ M.card+(S.biUnion F).card := (Finset.card_le_card sub).trans (Finset.card_union_le ..)
       _ ≤ cap z m := Nat.add_le_add bb fibers
       _ ≤ G := hG z m

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R3_H1_R1
