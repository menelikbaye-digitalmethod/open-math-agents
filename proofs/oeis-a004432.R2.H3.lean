import OMAReductions.R_oeis_a004432_R2

-- Credit: @MattGaiser

namespace A004432FactorSieve

def cap (N d e : Nat) : Nat := min 4096 (2^((N/d).log2/e+1))

def allowed (f : Bool) (p : Nat) : Bool :=
  decide ((p%8=1 ∨ p%8=(if f then 3 else 5)) ∧
    (p=3 ∨ p%3≠0) ∧ (p=5 ∨ p%5≠0) ∧ (p=7 ∨ p%7≠0) ∧
    (p=11 ∨ p%11≠0) ∧ (p=13 ∨ p%13≠0)) && decide (2 ≤ p)

/-- Internal nodes use small cofactor ranges; terminal nodes retain the final finite check. -/
def tree (N : Nat) (f : Bool) (leaf : Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, _, d => leaf d
  | r+1, lo, d =>
    if (N-1)/d < 4096 ∧ leaf d = true then true else
    let b := cap N d (r+2)
    decide (N ≤ d*b^(r+2)) &&
      ((List.range' lo (b-lo)).all fun p =>
        if allowed f p && decide (d*p^(r+2)<N) then
          match d*p with
          | 0 => false
          | j+1 => tree N f leaf r (p+1) (j+1)
        else true)

structure Row where
  p : Nat
  depth : Nat
  squares : Nat
  negatives : Nat

def rows : List Row :=
  [⟨3, 18, 2, 4⟩,
   ⟨5, 17, 18, 18⟩,
   ⟨7, 17, 22, 104⟩,
   ⟨11, 16, 570, 1476⟩,
   ⟨13, 16, 5658, 5658⟩,
   ⟨17, 15, 107286, 107286⟩,
   ⟨19, 15, 199410, 324876⟩,
   ⟨23, 15, 340830, 8047776⟩,
   ⟨29, 15, 332473074, 332473074⟩,
   ⟨31, 15, 303908790, 1843574856⟩,
   ⟨37, 14, 96068509338, 96068509338⟩,
   ⟨41, 14, 1870503675702, 1870503675702⟩,
   ⟨43, 14, 3678700564050, 5117392458156⟩,
   ⟨47, 14, 4626135339998, 136111353015328⟩,
   ⟨53, 14, 5310023542746834, 5310023542746834⟩,
   ⟨59, 14, 156326468341437114, 420134283961986372⟩,
   ⟨61, 14, 1662926210933060154, 1662926210933060154⟩,
   ⟨67, 13, 61808106872519771730, 85765845717156641196⟩,
   ⟨71, 13, 20052041432995567486, 2341131200001827039360⟩,
   ⟨73, 13, 9059857384996697084766, 9059857384996697084766⟩,
   ⟨79, 13, 89932533647391829339958, 514530376159922758013128⟩,
   ⟨83, 13, 2911111237809585785085594, 6760295319107447612563812⟩,
   ⟨89, 13, 526807005835216593886842678, 526807005835216593886842678⟩,
   ⟨97, 13, 152076272278209298711361952606, 152076272278209298711361952606⟩,
   ⟨101, 13, 1550432784880709368503235994226, 1550432784880709368503235994226⟩,
   ⟨103, 13, 1760368345969468176824550810518, 8380836455856367035149074832488⟩,
   ⟨107, 13, 50079290986288516948354744811034, 112179985842924846443223265477092⟩,
   ⟨109, 13, 473022961816146413042658758988474, 473022961816146413042658758988474⟩,
   ⟨113, 13, 8586949319576899938239170417650582, 8586949319576899938239170417650582⟩,
   ⟨127, 13, 30790515292689894969866990722818747158, 139350668167779336761820312993065358568⟩,
   ⟨131, 12, 736595995152387833549853625256200223418, 1985662940215119874157143234197945468228⟩]

def keepResidues (r : Row) : Nat := 2^r.p-1-r.squares

def keepNonresidues (r : Row) : Nat := r.squares+1

def pattern (r : Row) (a : Nat) : Nat :=
  if r.negatives.testBit a then keepResidues r else keepNonresidues r

def stripe (p mask k : Nat) : Nat :=
  mask * (((1 <<< (p * k)) - 1) / ((1 <<< p) - 1))

def sieve (d V : Nat) : List Row → Nat → Nat
  | [], b => b
  | _::_, 0 => 0
  | r::rs, b+1 =>
    if d%r.p=0 then sieve d V rs (b+1) else
      let k := V / r.p + 1
      let mask := pattern r (d%r.p)
      if V < r.p*k ∧ mask < 2^r.p then
        sieve d V rs ((b+1) &&& stripe r.p mask k)
      else sieve d V rs (b+1)

def leaf (N d : Nat) : Bool :=
  let V := (N-1)/d
  decide (V < 524288) && decide (sieve d V rows (((1 <<< V)-1) <<< 1) = 0)

def limit (j : Fin 4) : Nat :=
  if j.val = 3 then 2^39 else 2^(32+2*j.val)

def treePass (f : Bool) (j : Fin 4) : Bool :=
  tree (limit j) f (leaf (limit j)) (j.val+4) 0 1

def enabled (N : Nat) (f : Bool) (r d p : Nat) : Bool :=
  allowed f p && decide (d*p^(r+2)<N)

def branch (N : Nat) (f : Bool) (r d p : Nat) : Bool :=
  if enabled N f r d p then
    match d*p with
    | 0 => false
    | k+1 => tree N f (leaf N) r (p+1) (k+1)
  else true

abbrev tree_of_children (N : Nat) (f : Bool) (r lo d : Nat) (P : List Nat)
    (guard : decide (N ≤ d*(cap N d (r+2))^(r+2))=true)
    (cover : (List.range' lo (cap N d (r+2)-lo)).all
      (fun p => !(enabled N f r d p) || decide (p ∈ P))=true)
    (children : P.all (branch N f r d)=true) :
    tree N f (leaf N) (r+1) lo d = true := by
  rw [tree]
  split
  · rfl
  · apply Bool.and_eq_true_iff.mpr
    refine ⟨guard,?_⟩
    change (List.range' lo (cap N d (r+2)-lo)).all (branch N f r d)=true
    apply List.all_eq_true.mpr
    intro p hp
    have h := List.all_eq_true.mp cover p hp
    cases he : enabled N f r d p with
    | false => simp [branch,he]
    | true =>
      have hmem : p ∈ P := by simpa [he] using h
      exact List.all_eq_true.mp children p hmem

end A004432FactorSieve

namespace A004432FactorSieve

abbrev branch_of_record (N : Nat) (f : Bool) (r d p lo m : Nat)
    (hl : p + 1 = lo) (hm : d * p = m) (hp : 0 < m)
    (h : tree N f (leaf N) r lo m = true) : branch N f r d p=true := by
  cases m with
  | zero => omega
  | succ m =>
    unfold branch
    split
    · simpa only [hm,hl] using h
    · rfl

abbrev all_cons_of_records {α : Type} {g : α → Bool} {p : α} {ps : List α}
    (h : g p=true) (ht : ps.all g=true) : (p::ps).all g=true := by
  simp only [List.all_cons,h,ht,Bool.true_and]

abbrev tree_of_records (N : Nat) (f : Bool) (r parent lo d : Nat) (P : List Nat)
    (height : r+1=parent)
    (guard : decide (N ≤ d*(cap N d (r+2))^(r+2))=true)
    (cover : (List.range' lo (cap N d (r+2)-lo)).all
      (fun p => !(enabled N f r d p) || decide (p ∈ P))=true)
    (children : P.all (branch N f r d)=true) :
    tree N f (leaf N) parent lo d = true := by
  rw [←height]
  exact tree_of_children N f r lo d P guard cover children

abbrev pass_of_record (f : Bool) (j : Fin 4) (N r : Nat) (bound : limit j=N)
    (height : j.val+4=r) (h : tree N f (leaf N) r 0 1=true) : treePass f j=true := by
  unfold treePass
  rw [bound,height]
  exact h

end A004432FactorSieve

namespace A004432FactorSieve

open Finset

private abbrev allowed_prime (f : Bool) (p : ℕ) (hp : p.Prime)
    (hf : p%8=1 ∨ p%8=(if f then 3 else 5)) : allowed f p = true := by
  have test (q : ℕ) (hq : q.Prime) : p=q ∨ p%q≠0 := by
    by_cases he : p=q
    · exact Or.inl he
    · refine Or.inr fun h => he ?_
      exact ((Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h)).elim
        (fun e => (hq.ne_one e).elim) Eq.symm
  simp only [allowed,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨hf,test 3 (by decide),test 5 (by decide),test 7 (by decide),
       test 11 (by decide),test 13 (by decide)⟩,hp.two_le⟩

/-- Universal interpretation of the finite tree. The last cofactor can be
composite and the selected product need only divide n. -/
private abbrev tree_sound {N n : ℕ} (hn : 0 < n) (hnN : n < N)
    (three : Bool) {P : Prop} (leaf : ℕ → Bool)
    (hleaf : ∀ d, 0 < d → d ∣ n → leaf d = true → P) :
    ∀ (r lo d : ℕ) (s : Finset ℕ),
      0 < d → r+1 ≤ s.card → (∀ p ∈ s, lo ≤ p) →
      (∀ p ∈ s, p.Prime ∧ (p%8=1 ∨ p%8=(if three then 3 else 5))) →
      d * (∏ p ∈ s, p) ∣ n → tree N three leaf r lo d = true → P := by
  intro r
  induction r with
  | zero =>
    intro lo d s hd _ _ _ hdiv hcert
    exact hleaf d hd ((dvd_mul_right d _).trans hdiv) hcert
  | succ r ih =>
    intro lo d s hd hc hlow hfamily hdiv hcert
    by_cases hdleaf : leaf d = true
    · exact hleaf d hd ((dvd_mul_right d _).trans hdiv) hdleaf
    have hs : s.Nonempty := Finset.card_pos.mp (by omega)
    let p := s.min' hs
    have hp : p ∈ s := s.min'_mem hs
    have hmin (q : ℕ) (hq : q ∈ s) : p ≤ q := s.min'_le q hq
    have hpr := (hfamily p hp).1
    have hsize : p^(r+2) ≤ ∏ q ∈ s, q := by
      calc
        _ ≤ p^s.card := Nat.pow_le_pow_right hpr.pos (by omega)
        _ = ∏ _ ∈ s, p := by simp
        _ ≤ _ := Finset.prod_le_prod' hmin
    have hlt : d*p^(r+2) < N :=
      (Nat.mul_le_mul_left d hsize).trans_lt ((Nat.le_of_dvd hn hdiv).trans_lt hnN)
    have hnot : ¬ ((N-1)/d < 4096 ∧ leaf d = true) := fun h => hdleaf h.2
    simp only [tree,if_neg hnot] at hcert
    obtain ⟨hcut,hall⟩ := Bool.and_eq_true_iff.mp hcert
    let b := cap N d (r+2)
    have hB : N ≤ d*b^(r+2) := of_decide_eq_true hcut
    have hpb : p < b := by
      by_contra! hb
      exact (Nat.not_le_of_gt hlt) (hB.trans
        (Nat.mul_le_mul_left d (Nat.pow_le_pow_left hb _)))
    have hlo := hlow p hp
    have hpIn : p ∈ List.range' lo (b-lo) := List.mem_range'_1.mpr ⟨hlo,by omega⟩
    have hnext := List.all_eq_true.mp hall p hpIn
    have hh := allowed_prime three p hpr (hfamily p hp).2
    simp only [hh,decide_eq_true hlt,Bool.true_and,if_true] at hnext
    have hpos := Nat.mul_pos hd hpr.pos
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hgo : tree N three leaf r (p+1) (d*p) = true := by
      rw [hj] at hnext ⊢
      exact hnext
    apply ih (p+1) (d*p) (s.erase p) (Nat.mul_pos hd hpr.pos) ?_ ?_ ?_ ?_ hgo
    · rw [Finset.card_erase_of_mem hp]
      omega
    · intro q hq
      have h := Finset.mem_erase.mp hq
      have := hmin q h.2
      omega
    · intro q hq
      exact hfamily q (Finset.mem_of_mem_erase hq)
    · rw [Nat.mul_assoc,Finset.mul_prod_erase s (fun q : ℕ => q) hp]
      exact hdiv

end A004432FactorSieve

namespace A004432FactorSieve

/-- The upper bound is uniform across all the finite factor trees. -/
def SplitBelow132 (n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 131 ∧ ∃ t : ZMod p, t ≠ 0 ∧ t^2 + (n : ZMod p) = 0

/-- Each row records the two possible Euler-criterion signs. Checking one
residue at a time suffices because exponentiation respects multiplication. -/
private def Valid (r : Row) : Prop :=
  r.p.Prime ∧ 2 < r.p ∧ r.p ≤ 131 ∧ 524288 ≤ r.p*2^r.depth ∧
  ∀ a : Fin r.p,
    (0 < a.val → (r.p-a.val)^(r.p/2)%r.p =
      (if r.negatives.testBit a.val then 1 else r.p-1)) ∧
    ((keepResidues r).testBit a.val = false → a.val^(r.p/2)%r.p = 1) ∧
    ((keepNonresidues r).testBit a.val = false → a.val^(r.p/2)%r.p = r.p-1)

private instance (r : Row) : Decidable (Valid r) := by unfold Valid; infer_instance

private abbrev split_of_pair (d v : ℕ) (r : Row) (hr : Valid r) (hd : d%r.p ≠ 0)
    (hb : (pattern r (d%r.p)).testBit (v%r.p) = false) : SplitBelow132 (d*v) := by
  obtain ⟨hp,ho,hpB,_,table⟩ := hr
  let _ : Fact r.p.Prime := ⟨hp⟩
  have hdlt := Nat.mod_lt d hp.pos
  have hvlt := Nat.mod_lt v hp.pos
  have hdrow := (table ⟨d%r.p,hdlt⟩).1 (Nat.pos_of_ne_zero hd)
  have hvrow := (table ⟨v%r.p,hvlt⟩).2
  have ep : r.p/2 ≠ 0 := by omega
  have poweq : (-(d : ZMod r.p) * (v : ZMod r.p))^(r.p/2) = 1 := by
    rw [mul_pow]
    cases he : r.negatives.testBit (d%r.p) with
    | false =>
      simp only [pattern,he,Bool.false_eq_true,if_false] at hb
      have h₁ := congrArg (fun x : ℕ => (x : ZMod r.p)) hdrow
      have h₂ := congrArg (fun x : ℕ => (x : ZMod r.p)) (hvrow.2 hb)
      simp [he,Nat.cast_sub hdlt.le,Nat.cast_sub (show 1 ≤ r.p by omega)] at h₁ h₂
      rw [h₁,h₂]; ring
    | true =>
      simp only [pattern,he,if_true] at hb
      have h₁ := congrArg (fun x : ℕ => (x : ZMod r.p)) hdrow
      have h₂ := congrArg (fun x : ℕ => (x : ZMod r.p)) (hvrow.1 hb)
      simp [he,Nat.cast_sub hdlt.le] at h₁ h₂
      rw [h₁,h₂]; ring
  have hne : -(d : ZMod r.p) * (v : ZMod r.p) ≠ 0 := by
    intro h
    simp [h,zero_pow ep] at poweq
  obtain ⟨t,ht⟩ := (ZMod.euler_criterion r.p hne).mpr poweq
  refine ⟨r.p,hp,ho,hpB,t,?_,?_⟩
  · rintro rfl
    exact hne (by simpa using ht)
  · push_cast
    linear_combination -ht

private def ones (B : ℕ) : ℕ → ℕ
  | 0 => 0
  | l+1 => B * ones B l + 1

private abbrev ones_id {B : ℕ} (hB : 1 < B) (l : ℕ) :
    (B-1)*ones B l+1 = B^l := by
  induction l with
  | zero => simp [ones]
  | succ l ih =>
    rw [ones,pow_succ',← ih]
    have h : B-1+1=B := by omega
    nlinarith

/-- The geometric series repeats the p-bit mask without expanding a binary
tree of shifts during kernel reduction. -/
private abbrev stripe_keeps {p mask k i : ℕ} (hp : 0 < p) (hm : mask < 2^p)
    (hi : i < p*k) (hb : mask.testBit (i%p) = true) :
    (stripe p mask k).testBit i = true := by
  have hB : 1 < 2^p := Nat.one_lt_two_pow hp.ne'
  have hpos : 0 < 2^p-1 := by omega
  have he := ones_id hB k
  have he' : (2^p)^k-1 = ones (2^p) k * (2^p-1) := by
    rw [Nat.mul_comm]
    omega
  simp only [stripe,Nat.shiftLeft_eq,one_mul,pow_mul,he',Nat.mul_div_cancel _ hpos]
  suffices h : ∀ l i : ℕ, i < p*l → mask.testBit (i%p) = true →
      (mask * ones (2^p) l).testBit i = true from h _ _ hi hb
  intro l
  induction l with
  | zero => simp
  | succ l ih =>
    intro i hi hb
    rw [ones,show mask*(2^p*ones (2^p) l+1) =
      2^p*(mask*ones (2^p) l)+mask by ring,Nat.testBit_two_pow_mul_add _ hm]
    split
    · rename_i hlt
      simpa only [Nat.mod_eq_of_lt hlt] using hb
    · rename_i hle
      rw [Nat.mul_succ] at hi
      apply ih (i-p) (by omega)
      have h : ((i-p)+p)%p = i%p := by rw [Nat.sub_add_cancel (by omega)]
      simpa using (show mask.testBit (((i-p)+p)%p) = true by rw [h]; exact hb)

private abbrev sieve_keeps {d V v : ℕ} (hv : v ≤ V) (h : ¬ SplitBelow132 (d*v)) :
    ∀ (rs : List Row), (∀ r ∈ rs, Valid r) → ∀ b : ℕ, b.testBit v = true →
      (sieve d V rs b).testBit v = true := by
  intro rs
  induction rs with
  | nil => intro _ b hb; exact hb
  | cons r rs ih =>
    intro hall b hb
    have hr := hall r (by simp)
    have ht (q) (hq : q ∈ rs) := hall q (by simp [hq])
    have hb0 : b ≠ 0 := by rintro rfl; simp at hb
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb0
    rw [sieve]
    split
    · exact ih ht _ hb
    · rename_i ha
      dsimp only
      split
      · rename_i hc
        have he : (pattern r (d%r.p)).testBit (v%r.p) = true := by
          cases eh : (pattern r (d%r.p)).testBit (v%r.p) with
          | true => rfl
          | false => exact (h (split_of_pair d v r hr ha eh)).elim
        have hh := stripe_keeps hr.1.pos hc.2 (hv.trans_lt hc.1) he
        exact ih ht _ (by simp only [Nat.testBit_and,hb,hh,Bool.true_and])
      · exact ih ht _ hb

private abbrev leaf_sound {N n : ℕ} (hn : 0 < n) (hnN : n < N)
    (hr : ∀ r ∈ rows, Valid r) {d : ℕ} (hd : 0 < d) (hdn : d ∣ n)
    (hc : leaf N d = true) : SplitBelow132 n := by
  obtain ⟨v,rfl⟩ := hdn
  let V := (N-1)/d
  have hv0 : 0 < v := by by_contra! hz; simp [show v=0 by omega] at hn
  have hv : v ≤ V := (Nat.le_div_iff_mul_le hd).mpr (by rw [Nat.mul_comm]; omega)
  obtain ⟨_,hzero⟩ := Bool.and_eq_true_iff.mp hc
  have hZ : sieve d V rows (((1 <<< V)-1) <<< 1) = 0 := of_decide_eq_true hzero
  by_contra h
  have hb : (((1 <<< V)-1) <<< 1).testBit v = true := by
    rw [show (1 <<< V : ℕ) = 2^V by simp [Nat.shiftLeft_eq]]
    simp [Nat.testBit_shiftLeft,show 1≤v by omega,show v-1<V by omega]
  have he := sieve_keeps hv h rows hr _ hb
  simp [hZ] at he

end A004432FactorSieve

namespace A004432FactorSieve

/-- In the range left by the large-radicand estimate, excessive root
multiplicity gives a splitting prime at most 131. -/
abbrev finite_factor_sieve {n : ℕ} (hl : 2^30 ≤ n) (hu : n < 2^39) (f : Bool)
    (masks_valid : rows.all (fun r => decide (Valid r)) = true)
    (trees_valid : ∀ (j : Fin 4), tree (limit j) f (leaf (limit j)) (j.val+4) 0 1 = true)
    (hf : ∀ p ∈ n.primeFactors.erase 2, p%8=1 ∨ p%8=(if f then 3 else 5)) :
    2^(22+2*(n.primeFactors.erase 2).card) ≤ n ∨ SplitBelow132 n := by
  let s := n.primeFactors.erase 2
  let k := s.card
  change 2^(22+2*k) ≤ n ∨ _
  by_cases h : 2^(22+2*k) ≤ n
  · exact Or.inl h
  right
  have hn : 0 < n := by omega
  have hk : 5 ≤ k := by
    by_contra! hsmall
    have hx : 2^(22+2*k) ≤ 2^30 := Nat.pow_le_pow_right (by decide) (by omega)
    exact h (hx.trans hl)
  let j : Fin 4 := ⟨min (k-5) 3,by omega⟩
  have hN : n < limit j := by
    unfold limit
    change n < if min (k-5) 3 = 3 then _ else _
    split
    · exact hu
    · rename_i hlt
      have e : 32+2*j.val=22+2*k := by dsimp [j]; omega
      rw [e]
      omega
  have hs : j.val+4+1 ≤ s.card := by change min (k-5) 3+4+1 ≤ k; omega
  have hprod : 1*(∏ p ∈ s, p) ∣ n := by
    rw [one_mul]
    exact (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _)).trans
      n.prod_primeFactors_dvd
  exact tree_sound hn hN f (leaf (limit j))
    (fun _ hd hdn hc => leaf_sound hn hN (fun r hr =>
      of_decide_eq_true (List.all_eq_true.mp masks_valid r hr)) hd hdn hc)
    (j.val+4) 0 1 s (by decide) hs (fun _ _ => Nat.zero_le _)
    (fun p hp => ⟨(Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)),hf p hp⟩)
    hprod (trees_valid j)

end A004432FactorSieve

namespace A004432FactorSieve

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private abbrev masks_checked : rows.all (fun r => decide (Valid r)) = true := by
  decide +kernel

end A004432FactorSieve

namespace A004432FactorSieve

abbrev all_cons_of_child (N r d p : Nat) (f : Bool) {ps : List Nat}
    (hp : 0 < d*p) (h : tree N f (leaf N) r (p+1) (d*p) = true)
    (ht : ps.all (branch N f r d) = true) :
    (p::ps).all (branch N f r d) = true :=
  all_cons_of_records (branch_of_record N f r d p (p+1) (d*p) rfl rfl hp h) ht

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_18_1105 : tree 4294967296 false (leaf 4294967296) 1 18 1105 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_30_1885 : tree 4294967296 false (leaf 4294967296) 1 30 1885 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_38_2405 : tree 4294967296 false (leaf 4294967296) 1 38 2405 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_42_2665 : tree 4294967296 false (leaf 4294967296) 1 42 2665 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_54_3445 : tree 4294967296 false (leaf 4294967296) 1 54 3445 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_62_3965 : tree 4294967296 false (leaf 4294967296) 1 62 3965 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_74_4745 : tree 4294967296 false (leaf 4294967296) 1 74 4745 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_90_5785 : tree 4294967296 false (leaf 4294967296) 1 90 5785 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_98_6305 : tree 4294967296 false (leaf 4294967296) 1 98 6305 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_102_6565 : tree 4294967296 false (leaf 4294967296) 1 102 6565 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_110_7085 : tree 4294967296 false (leaf 4294967296) 1 110 7085 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_114_7345 : tree 4294967296 false (leaf 4294967296) 1 114 7345 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_138_8905 : tree 4294967296 false (leaf 4294967296) 1 138 8905 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_150_9685 : tree 4294967296 false (leaf 4294967296) 1 150 9685 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_158_10205 : tree 4294967296 false (leaf 4294967296) 1 158 10205 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_174_11245 : tree 4294967296 false (leaf 4294967296) 1 174 11245 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_182_11765 : tree 4294967296 false (leaf 4294967296) 1 182 11765 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_194_12545 : tree 4294967296 false (leaf 4294967296) 1 194 12545 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_198_12805 : tree 4294967296 false (leaf 4294967296) 1 198 12805 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_230_14885 : tree 4294967296 false (leaf 4294967296) 1 230 14885 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_234_15145 : tree 4294967296 false (leaf 4294967296) 1 234 15145 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_242_15665 : tree 4294967296 false (leaf 4294967296) 1 242 15665 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_258_16705 : tree 4294967296 false (leaf 4294967296) 1 258 16705 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_270_17485 : tree 4294967296 false (leaf 4294967296) 1 270 17485 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_278_18005 : tree 4294967296 false (leaf 4294967296) 1 278 18005 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_282_18265 : tree 4294967296 false (leaf 4294967296) 1 282 18265 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_290_18785 : tree 4294967296 false (leaf 4294967296) 1 290 18785 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_294_19045 : tree 4294967296 false (leaf 4294967296) 1 294 19045 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_314_20345 : tree 4294967296 false (leaf 4294967296) 1 314 20345 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_318_20605 : tree 4294967296 false (leaf 4294967296) 1 318 20605 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_338_21905 : tree 4294967296 false (leaf 4294967296) 1 338 21905 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_350_22685 : tree 4294967296 false (leaf 4294967296) 1 350 22685 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_354_22945 : tree 4294967296 false (leaf 4294967296) 1 354 22945 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_362_23465 : tree 4294967296 false (leaf 4294967296) 1 362 23465 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_374_24245 : tree 4294967296 false (leaf 4294967296) 1 374 24245 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_390_25285 : tree 4294967296 false (leaf 4294967296) 1 390 25285 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_398_25805 : tree 4294967296 false (leaf 4294967296) 1 398 25805 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_402_26065 : tree 4294967296 false (leaf 4294967296) 1 402 26065 = true := by
  decide +kernel

def Children_0_0_2_14_65 : List Nat := [17, 29, 37, 41, 53, 61, 73, 89, 97, 101, 109, 113, 137, 149, 157, 173, 181, 193, 197, 229, 233, 241, 257, 269, 277, 281, 289, 293, 313, 317, 337, 349, 353, 361, 373, 389, 397, 401]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_2_14_65 : tree 4294967296 false (leaf 4294967296) 2 14 65 = true := by
  exact tree_of_records 4294967296 false 1 2 14 65 Children_0_0_2_14_65
    rfl (by decide +kernel) (by decide +kernel)
    (all_cons_of_child 4294967296 1 65 17 false (ps := List.drop 1 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_18_1105
      (all_cons_of_child 4294967296 1 65 29 false (ps := List.drop 2 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_30_1885
      (all_cons_of_child 4294967296 1 65 37 false (ps := List.drop 3 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_38_2405
      (all_cons_of_child 4294967296 1 65 41 false (ps := List.drop 4 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_42_2665
      (all_cons_of_child 4294967296 1 65 53 false (ps := List.drop 5 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_54_3445
      (all_cons_of_child 4294967296 1 65 61 false (ps := List.drop 6 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_62_3965
      (all_cons_of_child 4294967296 1 65 73 false (ps := List.drop 7 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_74_4745
      (all_cons_of_child 4294967296 1 65 89 false (ps := List.drop 8 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_90_5785
      (all_cons_of_child 4294967296 1 65 97 false (ps := List.drop 9 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_98_6305
      (all_cons_of_child 4294967296 1 65 101 false (ps := List.drop 10 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_102_6565
      (all_cons_of_child 4294967296 1 65 109 false (ps := List.drop 11 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_110_7085
      (all_cons_of_child 4294967296 1 65 113 false (ps := List.drop 12 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_114_7345
      (all_cons_of_child 4294967296 1 65 137 false (ps := List.drop 13 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_138_8905
      (all_cons_of_child 4294967296 1 65 149 false (ps := List.drop 14 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_150_9685
      (all_cons_of_child 4294967296 1 65 157 false (ps := List.drop 15 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_158_10205
      (all_cons_of_child 4294967296 1 65 173 false (ps := List.drop 16 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_174_11245
      (all_cons_of_child 4294967296 1 65 181 false (ps := List.drop 17 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_182_11765
      (all_cons_of_child 4294967296 1 65 193 false (ps := List.drop 18 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_194_12545
      (all_cons_of_child 4294967296 1 65 197 false (ps := List.drop 19 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_198_12805
      (all_cons_of_child 4294967296 1 65 229 false (ps := List.drop 20 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_230_14885
      (all_cons_of_child 4294967296 1 65 233 false (ps := List.drop 21 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_234_15145
      (all_cons_of_child 4294967296 1 65 241 false (ps := List.drop 22 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_242_15665
      (all_cons_of_child 4294967296 1 65 257 false (ps := List.drop 23 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_258_16705
      (all_cons_of_child 4294967296 1 65 269 false (ps := List.drop 24 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_270_17485
      (all_cons_of_child 4294967296 1 65 277 false (ps := List.drop 25 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_278_18005
      (all_cons_of_child 4294967296 1 65 281 false (ps := List.drop 26 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_282_18265
      (all_cons_of_child 4294967296 1 65 289 false (ps := List.drop 27 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_290_18785
      (all_cons_of_child 4294967296 1 65 293 false (ps := List.drop 28 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_294_19045
      (all_cons_of_child 4294967296 1 65 313 false (ps := List.drop 29 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_314_20345
      (all_cons_of_child 4294967296 1 65 317 false (ps := List.drop 30 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_318_20605
      (all_cons_of_child 4294967296 1 65 337 false (ps := List.drop 31 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_338_21905
      (all_cons_of_child 4294967296 1 65 349 false (ps := List.drop 32 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_350_22685
      (all_cons_of_child 4294967296 1 65 353 false (ps := List.drop 33 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_354_22945
      (all_cons_of_child 4294967296 1 65 361 false (ps := List.drop 34 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_362_23465
      (all_cons_of_child 4294967296 1 65 373 false (ps := List.drop 35 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_374_24245
      (all_cons_of_child 4294967296 1 65 389 false (ps := List.drop 36 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_390_25285
      (all_cons_of_child 4294967296 1 65 397 false (ps := List.drop 37 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_398_25805
      (all_cons_of_child 4294967296 1 65 401 false (ps := List.drop 38 Children_0_0_2_14_65) (by decide) TreeCert_0_0_1_402_26065
      rfl))))))))))))))))))))))))))))))))))))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_30_2465 : tree 4294967296 false (leaf 4294967296) 1 30 2465 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_38_3145 : tree 4294967296 false (leaf 4294967296) 1 38 3145 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_42_3485 : tree 4294967296 false (leaf 4294967296) 1 42 3485 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_54_4505 : tree 4294967296 false (leaf 4294967296) 1 54 4505 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_62_5185 : tree 4294967296 false (leaf 4294967296) 1 62 5185 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_74_6205 : tree 4294967296 false (leaf 4294967296) 1 74 6205 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_90_7565 : tree 4294967296 false (leaf 4294967296) 1 90 7565 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_98_8245 : tree 4294967296 false (leaf 4294967296) 1 98 8245 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_102_8585 : tree 4294967296 false (leaf 4294967296) 1 102 8585 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_110_9265 : tree 4294967296 false (leaf 4294967296) 1 110 9265 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_114_9605 : tree 4294967296 false (leaf 4294967296) 1 114 9605 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_138_11645 : tree 4294967296 false (leaf 4294967296) 1 138 11645 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_150_12665 : tree 4294967296 false (leaf 4294967296) 1 150 12665 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_158_13345 : tree 4294967296 false (leaf 4294967296) 1 158 13345 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_174_14705 : tree 4294967296 false (leaf 4294967296) 1 174 14705 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_182_15385 : tree 4294967296 false (leaf 4294967296) 1 182 15385 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_194_16405 : tree 4294967296 false (leaf 4294967296) 1 194 16405 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_198_16745 : tree 4294967296 false (leaf 4294967296) 1 198 16745 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_230_19465 : tree 4294967296 false (leaf 4294967296) 1 230 19465 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_234_19805 : tree 4294967296 false (leaf 4294967296) 1 234 19805 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_242_20485 : tree 4294967296 false (leaf 4294967296) 1 242 20485 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_258_21845 : tree 4294967296 false (leaf 4294967296) 1 258 21845 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_270_22865 : tree 4294967296 false (leaf 4294967296) 1 270 22865 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_278_23545 : tree 4294967296 false (leaf 4294967296) 1 278 23545 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_282_23885 : tree 4294967296 false (leaf 4294967296) 1 282 23885 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_290_24565 : tree 4294967296 false (leaf 4294967296) 1 290 24565 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_294_24905 : tree 4294967296 false (leaf 4294967296) 1 294 24905 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_314_26605 : tree 4294967296 false (leaf 4294967296) 1 314 26605 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_318_26945 : tree 4294967296 false (leaf 4294967296) 1 318 26945 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_338_28645 : tree 4294967296 false (leaf 4294967296) 1 338 28645 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_350_29665 : tree 4294967296 false (leaf 4294967296) 1 350 29665 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_354_30005 : tree 4294967296 false (leaf 4294967296) 1 354 30005 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_1_362_30685 : tree 4294967296 false (leaf 4294967296) 1 362 30685 = true := by
  decide +kernel

def Children_0_0_2_18_85 : List Nat := [29, 37, 41, 53, 61, 73, 89, 97, 101, 109, 113, 137, 149, 157, 173, 181, 193, 197, 229, 233, 241, 257, 269, 277, 281, 289, 293, 313, 317, 337, 349, 353, 361]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_2_18_85 : tree 4294967296 false (leaf 4294967296) 2 18 85 = true := by
  exact tree_of_records 4294967296 false 1 2 18 85 Children_0_0_2_18_85
    rfl (by decide +kernel) (by decide +kernel)
    (all_cons_of_child 4294967296 1 85 29 false (ps := List.drop 1 Children_0_0_2_18_85) (by decide) TreeCert_0_0_1_30_2465
      (all_cons_of_child 4294967296 1 85 37 false (ps := List.drop 2 Children_0_0_2_18_85) (by decide) TreeCert_0_0_1_38_3145
      (all_cons_of_child 4294967296 1 85 41 false (ps := List.drop 3 Children_0_0_2_18_85) (by decide) TreeCert_0_0_1_42_3485
      (all_cons_of_child 4294967296 1 85 53 false (ps := List.drop 4 Children_0_0_2_18_85) (by decide) TreeCert_0_0_1_54_4505
      (all_cons_of_child 4294967296 1 85 61 false (ps := List.drop 5 Children_0_0_2_18_85) (by decide) TreeCert_0_0_1_62_5185
      (all_cons_of_child 4294967296 1 85 73 false (ps := List.drop 6 Children_0_0_2_18_85) (by decide) TreeCert_0_0_1_74_6205
      (all_cons_of_child 4294967296 1 85 89 false (ps := List.drop 7 Children_0_0_2_18_85) (by decide) TreeCert_0_0_1_90_7565
      (all_cons_of_child 4294967296 1 85 97 false (ps := List.drop 8 Children_0_0_2_18_85) (by decide) TreeCert_0_0_1_98_8245
      (all_cons_of_child 4294967296 1 85 101 false (ps := List.drop 9 Children_0_0_2_18_85) (by decide) TreeCert_0_0_1_102_8585
      (all_cons_of_child 4294967296 1 85 109 false (ps := List.drop 10 Children_0_0_2_18_85) (by decide) TreeCert_0_0_1_110_9265
      (all_cons_of_child 4294967296 1 85 113 false (ps := List.drop 11 Children_0_0_2_18_85) (by decide) TreeCert_0_0_1_114_9605
      (all_cons_of_child 4294967296 1 85 137 false (ps := List.drop 12 Children_0_0_2_18_85) (by decide) TreeCert_0_0_1_138_11645
      (all_cons_of_child 4294967296 1 85 149 false (ps := List.drop 13 Children_0_0_2_18_85) (by decide) TreeCert_0_0_1_150_12665
      (all_cons_of_child 4294967296 1 85 157 false (ps := List.drop 14 Children_0_0_2_18_85) (by decide) TreeCert_0_0_1_158_13345
      (all_cons_of_child 4294967296 1 85 173 false (ps := List.drop 15 Children_0_0_2_18_85) (by decide) TreeCert_0_0_1_174_14705
      (all_cons_of_child 4294967296 1 85 181 false (ps := List.drop 16 Children_0_0_2_18_85) (by decide) TreeCert_0_0_1_182_15385
      (all_cons_of_child 4294967296 1 85 193 false (ps := List.drop 17 Children_0_0_2_18_85) (by decide) TreeCert_0_0_1_194_16405
      (all_cons_of_child 4294967296 1 85 197 false (ps := List.drop 18 Children_0_0_2_18_85) (by decide) TreeCert_0_0_1_198_16745
      (all_cons_of_child 4294967296 1 85 229 false (ps := List.drop 19 Children_0_0_2_18_85) (by decide) TreeCert_0_0_1_230_19465
      (all_cons_of_child 4294967296 1 85 233 false (ps := List.drop 20 Children_0_0_2_18_85) (by decide) TreeCert_0_0_1_234_19805
      (all_cons_of_child 4294967296 1 85 241 false (ps := List.drop 21 Children_0_0_2_18_85) (by decide) TreeCert_0_0_1_242_20485
      (all_cons_of_child 4294967296 1 85 257 false (ps := List.drop 22 Children_0_0_2_18_85) (by decide) TreeCert_0_0_1_258_21845
      (all_cons_of_child 4294967296 1 85 269 false (ps := List.drop 23 Children_0_0_2_18_85) (by decide) TreeCert_0_0_1_270_22865
      (all_cons_of_child 4294967296 1 85 277 false (ps := List.drop 24 Children_0_0_2_18_85) (by decide) TreeCert_0_0_1_278_23545
      (all_cons_of_child 4294967296 1 85 281 false (ps := List.drop 25 Children_0_0_2_18_85) (by decide) TreeCert_0_0_1_282_23885
      (all_cons_of_child 4294967296 1 85 289 false (ps := List.drop 26 Children_0_0_2_18_85) (by decide) TreeCert_0_0_1_290_24565
      (all_cons_of_child 4294967296 1 85 293 false (ps := List.drop 27 Children_0_0_2_18_85) (by decide) TreeCert_0_0_1_294_24905
      (all_cons_of_child 4294967296 1 85 313 false (ps := List.drop 28 Children_0_0_2_18_85) (by decide) TreeCert_0_0_1_314_26605
      (all_cons_of_child 4294967296 1 85 317 false (ps := List.drop 29 Children_0_0_2_18_85) (by decide) TreeCert_0_0_1_318_26945
      (all_cons_of_child 4294967296 1 85 337 false (ps := List.drop 30 Children_0_0_2_18_85) (by decide) TreeCert_0_0_1_338_28645
      (all_cons_of_child 4294967296 1 85 349 false (ps := List.drop 31 Children_0_0_2_18_85) (by decide) TreeCert_0_0_1_350_29665
      (all_cons_of_child 4294967296 1 85 353 false (ps := List.drop 32 Children_0_0_2_18_85) (by decide) TreeCert_0_0_1_354_30005
      (all_cons_of_child 4294967296 1 85 361 false (ps := List.drop 33 Children_0_0_2_18_85) (by decide) TreeCert_0_0_1_362_30685
      rfl)))))))))))))))))))))))))))))))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_2_30_145 : tree 4294967296 false (leaf 4294967296) 2 30 145 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_2_38_185 : tree 4294967296 false (leaf 4294967296) 2 38 185 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_2_42_205 : tree 4294967296 false (leaf 4294967296) 2 42 205 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_2_54_265 : tree 4294967296 false (leaf 4294967296) 2 54 265 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_2_62_305 : tree 4294967296 false (leaf 4294967296) 2 62 305 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_2_74_365 : tree 4294967296 false (leaf 4294967296) 2 74 365 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_2_90_445 : tree 4294967296 false (leaf 4294967296) 2 90 445 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_2_98_485 : tree 4294967296 false (leaf 4294967296) 2 98 485 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_2_102_505 : tree 4294967296 false (leaf 4294967296) 2 102 505 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_2_110_545 : tree 4294967296 false (leaf 4294967296) 2 110 545 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_2_114_565 : tree 4294967296 false (leaf 4294967296) 2 114 565 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_2_138_685 : tree 4294967296 false (leaf 4294967296) 2 138 685 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_2_150_745 : tree 4294967296 false (leaf 4294967296) 2 150 745 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_2_158_785 : tree 4294967296 false (leaf 4294967296) 2 158 785 = true := by
  decide +kernel

def Children_0_0_3_6_5 : List Nat := [13, 17, 29, 37, 41, 53, 61, 73, 89, 97, 101, 109, 113, 137, 149, 157]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_3_6_5 : tree 4294967296 false (leaf 4294967296) 3 6 5 = true := by
  exact tree_of_records 4294967296 false 2 3 6 5 Children_0_0_3_6_5
    rfl (by decide +kernel) (by decide +kernel)
    (all_cons_of_child 4294967296 2 5 13 false (ps := List.drop 1 Children_0_0_3_6_5) (by decide) TreeCert_0_0_2_14_65
      (all_cons_of_child 4294967296 2 5 17 false (ps := List.drop 2 Children_0_0_3_6_5) (by decide) TreeCert_0_0_2_18_85
      (all_cons_of_child 4294967296 2 5 29 false (ps := List.drop 3 Children_0_0_3_6_5) (by decide) TreeCert_0_0_2_30_145
      (all_cons_of_child 4294967296 2 5 37 false (ps := List.drop 4 Children_0_0_3_6_5) (by decide) TreeCert_0_0_2_38_185
      (all_cons_of_child 4294967296 2 5 41 false (ps := List.drop 5 Children_0_0_3_6_5) (by decide) TreeCert_0_0_2_42_205
      (all_cons_of_child 4294967296 2 5 53 false (ps := List.drop 6 Children_0_0_3_6_5) (by decide) TreeCert_0_0_2_54_265
      (all_cons_of_child 4294967296 2 5 61 false (ps := List.drop 7 Children_0_0_3_6_5) (by decide) TreeCert_0_0_2_62_305
      (all_cons_of_child 4294967296 2 5 73 false (ps := List.drop 8 Children_0_0_3_6_5) (by decide) TreeCert_0_0_2_74_365
      (all_cons_of_child 4294967296 2 5 89 false (ps := List.drop 9 Children_0_0_3_6_5) (by decide) TreeCert_0_0_2_90_445
      (all_cons_of_child 4294967296 2 5 97 false (ps := List.drop 10 Children_0_0_3_6_5) (by decide) TreeCert_0_0_2_98_485
      (all_cons_of_child 4294967296 2 5 101 false (ps := List.drop 11 Children_0_0_3_6_5) (by decide) TreeCert_0_0_2_102_505
      (all_cons_of_child 4294967296 2 5 109 false (ps := List.drop 12 Children_0_0_3_6_5) (by decide) TreeCert_0_0_2_110_545
      (all_cons_of_child 4294967296 2 5 113 false (ps := List.drop 13 Children_0_0_3_6_5) (by decide) TreeCert_0_0_2_114_565
      (all_cons_of_child 4294967296 2 5 137 false (ps := List.drop 14 Children_0_0_3_6_5) (by decide) TreeCert_0_0_2_138_685
      (all_cons_of_child 4294967296 2 5 149 false (ps := List.drop 15 Children_0_0_3_6_5) (by decide) TreeCert_0_0_2_150_745
      (all_cons_of_child 4294967296 2 5 157 false (ps := List.drop 16 Children_0_0_3_6_5) (by decide) TreeCert_0_0_2_158_785
      rfl))))))))))))))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_3_14_13 : tree 4294967296 false (leaf 4294967296) 3 14 13 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_3_18_17 : tree 4294967296 false (leaf 4294967296) 3 18 17 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_3_30_29 : tree 4294967296 false (leaf 4294967296) 3 30 29 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_3_38_37 : tree 4294967296 false (leaf 4294967296) 3 38 37 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_3_42_41 : tree 4294967296 false (leaf 4294967296) 3 42 41 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_3_54_53 : tree 4294967296 false (leaf 4294967296) 3 54 53 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_3_62_61 : tree 4294967296 false (leaf 4294967296) 3 62 61 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_3_74_73 : tree 4294967296 false (leaf 4294967296) 3 74 73 = true := by
  decide +kernel

def Children_0_0_4_0_1 : List Nat := [5, 13, 17, 29, 37, 41, 53, 61, 73]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_0_4_0_1 : tree 4294967296 false (leaf 4294967296) 4 0 1 = true := by
  exact tree_of_records 4294967296 false 3 4 0 1 Children_0_0_4_0_1
    rfl (by decide +kernel) (by decide +kernel)
    (all_cons_of_child 4294967296 3 1 5 false (ps := List.drop 1 Children_0_0_4_0_1) (by decide) TreeCert_0_0_3_6_5
      (all_cons_of_child 4294967296 3 1 13 false (ps := List.drop 2 Children_0_0_4_0_1) (by decide) TreeCert_0_0_3_14_13
      (all_cons_of_child 4294967296 3 1 17 false (ps := List.drop 3 Children_0_0_4_0_1) (by decide) TreeCert_0_0_3_18_17
      (all_cons_of_child 4294967296 3 1 29 false (ps := List.drop 4 Children_0_0_4_0_1) (by decide) TreeCert_0_0_3_30_29
      (all_cons_of_child 4294967296 3 1 37 false (ps := List.drop 5 Children_0_0_4_0_1) (by decide) TreeCert_0_0_3_38_37
      (all_cons_of_child 4294967296 3 1 41 false (ps := List.drop 6 Children_0_0_4_0_1) (by decide) TreeCert_0_0_3_42_41
      (all_cons_of_child 4294967296 3 1 53 false (ps := List.drop 7 Children_0_0_4_0_1) (by decide) TreeCert_0_0_3_54_53
      (all_cons_of_child 4294967296 3 1 61 false (ps := List.drop 8 Children_0_0_4_0_1) (by decide) TreeCert_0_0_3_62_61
      (all_cons_of_child 4294967296 3 1 73 false (ps := List.drop 9 Children_0_0_4_0_1) (by decide) TreeCert_0_0_3_74_73
      rfl)))))))))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_1_5_0_1 : tree 17179869184 false (leaf 17179869184) 5 0 1 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_2_6_0_1 : tree 68719476736 false (leaf 68719476736) 6 0 1 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
abbrev TreeCert_0_3_7_0_1 : tree 549755813888 false (leaf 549755813888) 7 0 1 = true := by
  decide +kernel

private theorem family_tree_checks (j : Fin 4) : treePass false j = true := by
  fin_cases j
  · exact pass_of_record false _ 4294967296 4 rfl rfl TreeCert_0_0_4_0_1
  · exact pass_of_record false _ 17179869184 5 rfl rfl TreeCert_0_1_5_0_1
  · exact pass_of_record false _ 68719476736 6 rfl rfl TreeCert_0_2_6_0_1
  · exact pass_of_record false _ 549755813888 7 rfl rfl TreeCert_0_3_7_0_1

private theorem coverage : OMA.R_oeis_a004432_R2.H3 := by
  intro s hl hu hf
  exact finite_factor_sieve hl hu false masks_checked family_tree_checks hf

end A004432FactorSieve

theorem OMA.solution : OMA.R_oeis_a004432_R2.H3 := A004432FactorSieve.coverage
