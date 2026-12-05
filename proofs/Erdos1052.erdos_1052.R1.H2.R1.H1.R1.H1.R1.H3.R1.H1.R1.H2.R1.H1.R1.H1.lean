import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
-- Credit: @ryansolves

namespace SingleThreeCore

def pathOK (r : ℕ) : List ℕ → Prop
  | [] => True
  | s :: rest => 2*r ≤ s+1 ∧ pathOK s rest

def pathProduct (r : ℕ) (rest : List ℕ) : ℚ :=
  ((r : ℚ)+1)/r * (rest.map (fun s : ℕ => ((s : ℚ)+1)/s)).prod

theorem path_cap {r : ℕ} {rest : List ℕ} (hr : 2 ≤ r) (h : pathOK r rest) :
    pathProduct r rest ≤ ((r : ℚ)+1)/(r-1) := by
  induction rest generalizing r with
  | nil =>
    simp only [pathProduct, List.map_nil, List.prod_nil, mul_one]
    have hr' : (2:ℚ) ≤ r := by exact_mod_cast hr
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith
  | cons s tail ih =>
    obtain ⟨hs, htail⟩ := h
    have hs2 : 2 ≤ s := by omega
    have hrest := ih hs2 htail
    have hr' : (2:ℚ) ≤ r := by exact_mod_cast hr
    have hs' : (2:ℚ) ≤ s := by exact_mod_cast hs2
    have hg : (2:ℚ)*r ≤ s+1 := by exact_mod_cast hs
    have hrat : ((s:ℚ)+1)/(s-1) ≤ (r:ℚ)/(r-1) := by
      apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
      nlinarith
    calc pathProduct r (s::tail) = ((r:ℚ)+1)/r * pathProduct s tail := by
          simp [pathProduct, mul_assoc]
         _ ≤ ((r:ℚ)+1)/r * ((r:ℚ)/(r-1)) :=
          mul_le_mul_of_nonneg_left (hrest.trans hrat) (by positivity)
         _ = _ := by field_simp

def trial (n : ℕ) : Bool :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47].all (fun p => n == p || n % p != 0)

def chainBound : ℕ → ℕ → ℚ
  | 0,r => ((r:ℚ)+1)/(r-1)
  | depth+1,r =>
    let options := [2,4,6,8,12].map fun k : ℕ =>
      if trial (k*r-1) then chainBound depth (k*r-1) else 1
    ((r:ℚ)+1)/r * options.foldl max ((14*r:ℚ)/(14*r-2))

def rootBound (u v : ℕ) : ℚ :=
  let r := 2^u*3^v-1
  if 7 ≤ r ∧ trial r then chainBound 3 r else 1

def smallProduct : ℚ :=
  ((List.range 16).map fun i => ((List.range 11).map (rootBound (i+1))).prod).prod

def tailSum : ℚ := 6/(2^16) + 2/(3^10)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem certificate : smallProduct/(1-tailSum) < 187/100 := by decide +kernel

end SingleThreeCore

namespace SingleThreeCore

def legal (r : ℕ) : List ℕ → Prop
  | [] => True
  | s :: tail => (∃ k : ℕ, 2 ≤ k ∧ k%2=0 ∧ ¬ 5 ∣ k ∧ s+1=k*r) ∧ s.Prime ∧ legal s tail

theorem legal_geometry {r : ℕ} {rest : List ℕ} (hr : 7 ≤ r) (h : legal r rest) :
    pathOK r rest := by
  induction rest generalizing r with
  | nil => trivial
  | cons s tail ih =>
    obtain ⟨⟨k,hk,_,_,hs⟩,_,ht⟩ := h
    have hg : 2*r ≤ s+1 := hs ▸ Nat.mul_le_mul_right r hk
    exact ⟨hg,ih (by omega) ht⟩

theorem trial_accepts_prime {q : ℕ} (hq : q.Prime) : trial q = true := by
  unfold trial
  apply List.all_eq_true.mpr
  intro p hp
  have two : 2 ≤ p := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    omega
  by_cases h : q=p
  · simp [h]
  · have nd : ¬ p ∣ q := fun hd => h ((Nat.dvd_prime_two_le hq two).mp hd).symm
    simpa [h] using (show q%p ≠ 0 from fun z => nd (Nat.dvd_of_mod_eq_zero z))

private theorem fold_ge_start (xs : List ℚ) (a : ℚ) : a ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => exact (le_max_left a x).trans (ih _)

private theorem fold_ge_member (xs : List ℚ) (a x : ℚ) (h : x∈xs) : x ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => simp at h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl | h'
    · exact (le_max_right a x).trans (fold_ge_start _ _)
    · exact ih _ h'

theorem legal_path_bound {r : ℕ} {rest : List ℕ} (hr : 7 ≤ r) (h : legal r rest) (d : ℕ) :
    pathProduct r rest ≤ chainBound d r := by
  induction d generalizing r rest with
  | zero => exact path_cap (by omega) (legal_geometry hr h)
  | succ d ih =>
    let opts := [2,4,6,8,12].map fun k : ℕ =>
      if trial (k*r-1) then chainBound d (k*r-1) else 1
    let start : ℚ := (14*r:ℚ)/(14*r-2)
    have base : start ≤ opts.foldl max start := fold_ge_start _ _
    have hr' : (7:ℚ) ≤ r := by exact_mod_cast hr
    change pathProduct r rest ≤ ((r:ℚ)+1)/r * opts.foldl max start
    cases rest with
    | nil =>
      have one : 1 ≤ start := by
        change 1 ≤ (14*r:ℚ)/(14*r-2)
        apply (le_div_iff₀ (by linarith)).mpr
        linarith
      simp only [pathProduct, List.map_nil, List.prod_nil]
      exact mul_le_mul_of_nonneg_left (one.trans base) (by positivity)
    | cons s tail =>
      obtain ⟨⟨k,hk,even,no5,eq⟩,hs,ht⟩ := h
      have geom : 2*r ≤ s+1 := eq ▸ Nat.mul_le_mul_right r hk
      have hs7 : 7 ≤ s := by omega
      have peel : pathProduct r (s::tail) = ((r:ℚ)+1)/r * pathProduct s tail := by
        simp [pathProduct]
      rw [peel]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      by_cases big : 14 ≤ k
      · have bound := path_cap (show 2 ≤ s by omega) (legal_geometry hs7 ht)
        have sm : 14*r ≤ s+1 := eq ▸ Nat.mul_le_mul_right r big
        have hsm : (14:ℚ)*r ≤ s+1 := by exact_mod_cast sm
        have hs' : (7:ℚ) ≤ s := by exact_mod_cast hs7
        apply bound.trans (le_trans _ base)
        dsimp [start]
        apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
        nlinarith
      · have mem : k ∈ ([2,4,6,8,12] : List ℕ) := by
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          omega
        have eq' : k*r-1=s := by omega
        have member : chainBound d s ∈ opts := by
          apply List.mem_map.mpr
          exact ⟨k,mem,by simp [eq',trial_accepts_prime hs]⟩
        exact (ih hs7 ht).trans (fold_ge_member _ _ _ member)

end SingleThreeCore

namespace SingleThreeCore
open Finset

theorem product_le_geometric_tail {α : Type*} (s : Finset α) (w : α → ℚ)
    (hn : ∀ i ∈ s, 0 ≤ w i) (hs : ∑ i ∈ s, w i < 1) :
    (∏ i ∈ s, (1+w i)) ≤ 1/(1-∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha] at hs
    have wa : 0 ≤ w a := hn a (mem_insert_self _ _)
    have nn : ∀ i ∈ s, 0 ≤ w i := fun i hi => hn i (mem_insert_of_mem hi)
    have sn : 0 ≤ ∑ i ∈ s, w i := sum_nonneg nn
    have sc : ∑ i ∈ s, w i < 1 := by linarith
    have bound := ih nn sc
    rw [prod_insert ha,sum_insert ha]
    calc (1+w a)*(∏ i ∈ s, (1+w i)) ≤ (1+w a)*(1/(1-∑ i ∈ s, w i)) :=
          mul_le_mul_of_nonneg_left bound (by linarith)
         _ ≤ 1/(1-(w a+∑ i ∈ s, w i)) := by
          rw [mul_one_div]
          apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
          nlinarith [mul_nonneg wa sn, sq_nonneg (w a)]

private theorem sum_identity (q C : ℚ) (hc : 1+C*q=C) (n : ℕ) :
    (∑ i ∈ range n, q^i)+C*q^n=C := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,pow_succ]
    linear_combination ih + q^n*hc

theorem rectangular_bound (U V m n : ℕ) :
    (∑ i ∈ range m, ∑ j ∈ range n, 4*(1/2:ℚ)^(U+i)*(1/3:ℚ)^(V+j)) ≤
        12*(1/2:ℚ)^U*(1/3:ℚ)^V := by
  have a := sum_identity (1/2) 2 (by norm_num) m
  have b := sum_identity (1/3) (3/2) (by norm_num) n
  have a' : (∑ i ∈ range m, (1/2:ℚ)^i) ≤ 2 := by linarith [show 0 ≤ (1/2:ℚ)^m by positivity]
  have b' : (∑ j ∈ range n, (1/3:ℚ)^j) ≤ 3/2 := by linarith [show 0 ≤ (1/3:ℚ)^n by positivity]
  have eq : (∑ i ∈ range m, ∑ j ∈ range n, 4*(1/2:ℚ)^(U+i)*(1/3:ℚ)^(V+j)) =
      (4*(1/2:ℚ)^U*(1/3:ℚ)^V)*
      ((∑ i ∈ range m,(1/2:ℚ)^i)*(∑ j ∈ range n,(1/3:ℚ)^j)) := by
    simp only [Finset.mul_sum, Finset.sum_mul, pow_add]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    ring
  rw [eq]
  have sm := mul_le_mul a' b' (by positivity) (by norm_num)
  calc _ ≤ 4*(1/2:ℚ)^U*(1/3:ℚ)^V*(2*(3/2)) :=
          mul_le_mul_of_nonneg_left sm (by positivity)
       _ = _ := by ring

theorem outside_rectangles (m n : ℕ) :
    (∑ i ∈ range m, ∑ j ∈ range n, 4*(1/2:ℚ)^(17+i)*(1/3:ℚ)^(0+j)) +
    (∑ i ∈ range m, ∑ j ∈ range n, 4*(1/2:ℚ)^(1+i)*(1/3:ℚ)^(11+j)) ≤ tailSum := by
  have h := add_le_add (rectangular_bound 17 0 m n) (rectangular_bound 1 11 m n)
  exact h.trans (by norm_num [tailSum])

end SingleThreeCore

namespace SingleThreeCore
open Finset

def closed (P : Finset ℕ) : Prop :=
  ∀ c : ℕ, c.Prime → 5 ≤ c → ∀ p ∈ P, c ∣ p+1 → c ∈ P

def uniqueUse (P : Finset ℕ) : Prop :=
  ∀ c : ℕ, c.Prime → 5 ≤ c → ∀ p ∈ P, ∀ q ∈ P, c ∣ p+1 → c ∣ q+1 → p=q

theorem edge_multiplier {P : Finset ℕ} (pr : ∀ x ∈ P, x.Prime ∧ 7 ≤ x)
    (cl : closed P) {r s : ℕ} (hr : r ∈ P) (hs : s ∈ P) (hd : r ∣ s+1) :
    ∃ k : ℕ, 2 ≤ k ∧ k%2=0 ∧ ¬ 5 ∣ k ∧ s+1=k*r := by
  obtain ⟨k,eq⟩ := hd
  have hr7 := (pr r hr).2
  have hs7 := (pr s hs).2
  have oddR := (pr r hr).1.odd_of_ne_two (by omega)
  have oddS := (pr s hs).1.odd_of_ne_two (by omega)
  have evenS : 2 ∣ s+1 := by obtain ⟨j,hj⟩ := oddS; omega
  rw [eq] at evenS
  have evenK : 2 ∣ k := (Nat.prime_two.dvd_mul.mp evenS).resolve_left (by
    obtain ⟨j,hj⟩ := oddR
    omega)
  have pos : k ≠ 0 := fun hz => by simp [hz] at eq
  refine ⟨k,by omega,by omega,?_,eq.trans (Nat.mul_comm _ _)⟩
  intro d5
  have g := cl 5 (by decide) (by decide) s hs (eq ▸ dvd_mul_of_dvd_right d5 r)
  have := (pr 5 g).2
  omega

theorem extract_path {P : Finset ℕ} (pr : ∀ x ∈ P, x.Prime ∧ 7 ≤ x)
    (cl : closed P) (un : uniqueUse P) (r : ℕ) (hr : r ∈ P) :
    ∃ xs : List ℕ, legal r xs ∧ (r::xs).Nodup ∧
      (∀ v ∈ r::xs, v ∈ P ∧ r ≤ v) ∧
      (∀ v ∈ r::xs, ∀ q ∈ P, v ∣ q+1 → q ∈ r::xs) := by
  classical
  by_cases child : ∃ s ∈ P, r ∣ s+1
  · obtain ⟨s,hs,div⟩ := child
    obtain ⟨k,hk,hev,hn5,eq⟩ := edge_multiplier pr cl hr hs div
    have hr7 := (pr r hr).2
    have growth : 2*r ≤ s+1 := eq ▸ Nat.mul_le_mul_right r hk
    have rs : r<s := by omega
    obtain ⟨xs,leg,nd,inside,safe⟩ := extract_path pr cl un s hs
    refine ⟨s::xs,⟨⟨k,hk,hev,hn5,eq⟩,(pr s hs).1,leg⟩,?_,?_,?_⟩
    · apply List.nodup_cons.mpr
      exact ⟨fun h => (Nat.not_le_of_gt rs) (inside r h).2,nd⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | h
      · exact ⟨hr,le_rfl⟩
      · exact ⟨(inside v h).1,rs.le.trans (inside v h).2⟩
    · intro v hv q hq dvd
      rcases List.mem_cons.mp hv with eqv | h
      · subst v
        have e := un r (pr r hr).1 (by omega) q hq s hs dvd div
        simp [e]
      · exact List.mem_cons_of_mem _ (safe v h q hq dvd)
  · refine ⟨[],trivial,by simp,?_,?_⟩
    · simpa using hr
    · intro v hv q hq dvd
      have eq : v=r := by simpa using hv
      exact (child ⟨q,hq,eq ▸ dvd⟩).elim
termination_by P.sup id - r
decreasing_by
  have cap : s ≤ P.sup id := Finset.le_sup (f:=id) hs
  omega

def smoothRoot (r : ℕ) : Prop := ∀ c : ℕ, c.Prime → 5 ≤ c → ¬ c ∣ r+1

theorem forest_product (P : Finset ℕ) (pr : ∀ x ∈ P, x.Prime ∧ 7 ≤ x)
    (cl : closed P) (un : uniqueUse P) (W : ℕ → ℚ)
    (hW : ∀ r, r.Prime → 7 ≤ r → smoothRoot r → ∀ xs, legal r xs → pathProduct r xs ≤ W r) :
    ∃ R : Finset ℕ, R ⊆ P ∧ (∀ r ∈ R, smoothRoot r) ∧
      (∏ p ∈ P, ((p:ℚ)+1)/p) ≤ ∏ r ∈ R, W r := by
  classical
  by_cases empty : P.Nonempty
  · let r := P.min' empty
    have hr : r ∈ P := P.min'_mem _
    have hr7 := (pr r hr).2
    have smooth : smoothRoot r := by
      intro c cp hc hd
      have cm := cl c cp hc r hr hd
      obtain ⟨k,hk,_,_,eq⟩ := edge_multiplier pr cl cm hr hd
      have gg : 2*c ≤ r+1 := eq ▸ Nat.mul_le_mul_right c hk
      have minimal : r ≤ c := P.min'_le _ cm
      omega
    obtain ⟨xs,leg,nd,inside,safe⟩ := extract_path pr cl un r hr
    let path := (r::xs).toFinset
    let Q := P \ path
    have sub : path ⊆ P := fun x hx => (inside x (List.mem_toFinset.mp hx)).1
    have rem : ∀ x ∈ Q, x ∈ P := fun _ hx => (mem_sdiff.mp hx).1
    have prQ : ∀ x ∈ Q, x.Prime ∧ 7 ≤ x := fun x hx => pr x (rem x hx)
    have clQ : closed Q := by
      intro c cp hc q hq hd
      refine mem_sdiff.mpr ⟨cl c cp hc q (rem q hq) hd,?_⟩
      intro cpath
      exact (mem_sdiff.mp hq).2 (List.mem_toFinset.mpr (safe c (List.mem_toFinset.mp cpath) q (rem q hq) hd))
    have unQ : uniqueUse Q := fun c cp hc p hp q hq =>
      un c cp hc p (rem p hp) q (rem q hq)
    have rp : r ∈ path := List.mem_toFinset.mpr (List.mem_cons_self ..)
    have rn : r ∉ Q := fun h => (mem_sdiff.mp h).2 rp
    have proper : Q ⊂ P := Finset.ssubset_iff_of_subset (show Q ⊆ P from rem) |>.mpr ⟨r,hr,rn⟩
    have card : Q.card < P.card := Finset.card_lt_card proper
    obtain ⟨R,hR,hroots,hprod⟩ := forest_product Q prQ clQ unQ W hW
    have nr : r ∉ R := fun h => rn (hR h)
    refine ⟨insert r R,insert_subset hr (fun _ h => rem _ (hR h)),?_,?_⟩
    · intro x hx
      rcases mem_insert.mp hx with e | h
      · exact e ▸ smooth
      · exact hroots x h
    · let f := fun p : ℕ => ((p:ℚ)+1)/p
      have pathBound : path.prod f ≤ W r := by
        rw [show path.prod f = (List.map f (r::xs)).prod from List.prod_toFinset f nd]
        exact hW r (pr r hr).1 hr7 smooth xs leg
      have posQ : 0 ≤ Q.prod f := prod_nonneg (fun i _ => by change 0 ≤ ((i:ℚ)+1)/(i:ℚ); positivity)
      have posW : 0 ≤ W r := (prod_nonneg (fun i (_ : i ∈ path) => by change 0 ≤ ((i:ℚ)+1)/(i:ℚ); positivity)).trans pathBound
      rw [prod_insert nr,← Finset.prod_sdiff sub]
      change Q.prod f * path.prod f ≤ W r * R.prod W
      rw [mul_comm (W r)]
      exact mul_le_mul hprod pathBound (by exact prod_nonneg (fun i _ => by change 0 ≤ ((i:ℚ)+1)/(i:ℚ); positivity))
        (posQ.trans hprod)
  · have pe := Finset.not_nonempty_iff_eq_empty.mp empty
    exact ⟨∅,by simp,by simp,by simp [pe]⟩
termination_by P.card
decreasing_by exact card

end SingleThreeCore

namespace SingleThreeCore
open Finset

abbrev Pair := ℕ × ℕ
def box : Finset Pair := range 16 ×ˢ range 11
def rootMass (x : Pair) : ℚ := 4*(1/2:ℚ)^(x.1+1)*(1/3:ℚ)^x.2
def boxWeight (x : Pair) : ℚ :=
  if x ∈ box then rootBound (x.1+1) x.2 else 1+rootMass x

theorem rootBound_one (u v : ℕ) : 1 ≤ rootBound u v := by
  let r : ℕ := 2^u*3^v-1
  change 1 ≤ if 7 ≤ r ∧ trial r then chainBound 3 r else 1
  split
  · rename_i h
    have hr : 7 ≤ r := h.1
    have pos : (0:ℚ)<r := by exact_mod_cast (show 0<r by omega)
    have one : 1 ≤ ((r:ℚ)+1)/r := (le_div_iff₀ pos).mpr (by linarith)
    apply one.trans
    simpa [pathProduct] using (legal_path_bound (r:=r) (rest:=[]) hr trivial 3)
  · rfl

theorem box_product : (∏ x ∈ box, rootBound (x.1+1) x.2) = smallProduct := by
  rw [box,Finset.prod_product]
  unfold smallProduct
  have li (n : ℕ) (f : ℕ → ℚ) :
      (∏ i ∈ range n, f i) = ((List.range n).map f).prod := by
    have same : (List.range n).toFinset = range n := by ext; simp
    rw [← same]
    exact List.prod_toFinset f List.nodup_range
  simp only [li]

private theorem shifted_sum (S : Finset Pair) (a b N : ℕ)
    (h : ∀ x ∈ S, a ≤ x.1 ∧ b ≤ x.2 ∧ x.1<N ∧ x.2<N) :
    (∑ x ∈ S, rootMass x) ≤
    ∑ i ∈ range N, ∑ j ∈ range N, 4*(1/2:ℚ)^(a+1+i)*(1/3:ℚ)^(b+j) := by
  let f := fun x : Pair => (x.1-a,x.2-b)
  let w := fun x : Pair => 4*(1/2:ℚ)^(a+1+x.1)*(1/3:ℚ)^(b+x.2)
  have sub : S.image f ⊆ range N ×ˢ range N := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨_,_,h₁,h₂⟩ := h x hx
    simpa [f] using And.intro (show x.1-a<N by omega) (show x.2-b<N by omega)
  have eq : (∑ y ∈ S.image f, w y) = ∑ x ∈ S, rootMass x := by
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro x hx
      obtain ⟨h₁,h₂,_,_⟩ := h x hx
      simp only [f,w,rootMass]
      rw [show a+1+(x.1-a)=x.1+1 by omega,show b+(x.2-b)=x.2 by omega]
    · intro x hx y hy e
      obtain ⟨h₁,h₂,_,_⟩ := h x hx
      obtain ⟨h₃,h₄,_,_⟩ := h y hy
      have e₁ := congrArg Prod.fst e
      have e₂ := congrArg Prod.snd e
      dsimp [f] at e₁ e₂
      exact Prod.ext (by omega) (by omega)
  rw [← eq]
  have le := Finset.sum_le_sum_of_subset_of_nonneg sub (f:=w) (fun i _ _ => by dsimp [w]; positivity)
  simpa [Finset.sum_product,w] using le

theorem outside_budget (E : Finset Pair) (h : ∀ x ∈ E, x ∉ box) :
    E.sum rootMass ≤ tailSum := by
  let N:= E.sup (fun x => max x.1 x.2) + 1
  have lt (x : Pair) (hx : x∈E) : x.1<N ∧ x.2<N := by
    have cap := Finset.le_sup (f:=fun y : Pair => max y.1 y.2) hx
    dsimp [N]
    omega
  let S:= E.filter (fun x => 16 ≤ x.1)
  have first := shifted_sum S 16 0 N (by
    intro x hx
    obtain ⟨hx,lo⟩ := Finset.mem_filter.mp hx
    exact ⟨lo,Nat.zero_le _,lt x hx⟩)
  have second := shifted_sum (E \ S) 0 11 N (by
    intro x hx
    obtain ⟨hx,no⟩ := Finset.mem_sdiff.mp hx
    have notbox := h x hx
    have low : x.1<16 := by
      by_contra! hc
      exact no (Finset.mem_filter.mpr ⟨hx,hc⟩)
    have high : 11 ≤ x.2 := by
      by_contra! t
      exact notbox (Finset.mem_product.mpr ⟨Finset.mem_range.mpr low,Finset.mem_range.mpr t⟩)
    exact ⟨Nat.zero_le _,high,lt x hx⟩)
  have add := add_le_add first second
  rw [add_comm (S.sum rootMass) _, Finset.sum_sdiff (show S ⊆ E from Finset.filter_subset ..)] at add
  exact add.trans (outside_rectangles N N)

theorem weight_budget (E : Finset Pair) : E.prod boxWeight ≤ 187/100 := by
  let I := E ∩ box
  let O := E \ I
  have sub : I ⊆ E := Finset.inter_subset_left
  have hi : I.prod boxWeight ≤ smallProduct := by
    rw [← box_product]
    have eq : I.prod boxWeight = ∏ x ∈ I, rootBound (x.1+1) x.2 := by
      apply Finset.prod_congr rfl
      intro x hx
      simp [boxWeight,(Finset.mem_inter.mp hx).2]
    rw [eq]
    exact Finset.prod_le_prod_of_subset_of_one_le Finset.inter_subset_right
      (fun x _ => le_trans zero_le_one (rootBound_one _ _)) (fun x _ _ => rootBound_one _ _)
  have out : ∀ x ∈ O, x ∉ box := fun x hx b => (Finset.mem_sdiff.mp hx).2
    (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hx).1,b⟩)
  have budget := outside_budget O out
  have sumSmall : tailSum<1 := by norm_num [tailSum]
  have pos : ∀ x ∈ O, 0 ≤ rootMass x := fun x _ => by unfold rootMass; positivity
  have ho : O.prod boxWeight ≤ 1/(1-tailSum) := by
    have eq : O.prod boxWeight = ∏ x ∈ O, (1+rootMass x) :=
      Finset.prod_congr rfl (fun x hx => by simp [boxWeight,out x hx])
    rw [eq]
    apply (product_le_geometric_tail O rootMass pos (budget.trans_lt sumSmall)).trans
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    linarith
  have iPos : 0 ≤ I.prod boxWeight := prod_nonneg (fun x hx => by
    simp [boxWeight,(Finset.mem_inter.mp hx).2]
    exact (rootBound_one _ _).trans' zero_le_one)
  rw [← Finset.prod_sdiff sub]
  change O.prod boxWeight * I.prod boxWeight ≤ _
  have combo := mul_le_mul ho hi iPos (div_nonneg zero_le_one (by linarith))
  apply combo.trans
  simpa [div_eq_mul_inv,mul_comm] using certificate.le

end SingleThreeCore

namespace SingleThreeCore
open Finset

def coord (r : ℕ) : Pair := ((r+1).factorization 2-1,(r+1).factorization 3)

theorem decode {r : ℕ} (rp : r.Prime) (hr : 7 ≤ r) (hs : smoothRoot r) :
    r+1=2^((coord r).1+1)*3^(coord r).2 := by
  have oddR := rp.odd_of_ne_two (by omega)
  have dt : 2 ∣ r+1 := by obtain ⟨k,hk⟩ := oddR; omega
  have up := Nat.prime_two.factorization_pos_of_dvd (by omega : r+1 ≠ 0) dt
  have sub : (r+1).primeFactors ⊆ ({2,3}:Finset ℕ) := by
    intro c hc
    obtain ⟨cp,cd,_⟩ := Nat.mem_primeFactors.mp hc
    have small : c ≤ 4 := by by_contra! hh; exact hs c cp hh cd
    have cases' : ∀ k : ℕ, k ≤ 4 → k.Prime → k=2 ∨ k=3 := by
      intro k hk
      interval_cases k <;> decide
    simpa using cases' c small cp
  have eq := Nat.prod_primeFactors_pow_factorization (n:=r+1) (by omega)
  rw [Finset.prod_subset sub (fun p _ hp => by
    have hz : (r+1).factorization p=0 := by
      exact Finsupp.notMem_support_iff.mp hp
    simp [hz])] at eq
  simpa [coord,show (r+1).factorization 2-1+1=(r+1).factorization 2 by omega] using eq

theorem root_majorizes {r : ℕ} (rp : r.Prime) (hr : 7 ≤ r) (hs : smoothRoot r)
    (xs : List ℕ) (leg : legal r xs) : pathProduct r xs ≤ boxWeight (coord r) := by
  have eq := decode rp hr hs
  have back : 2^((coord r).1+1)*3^(coord r).2-1=r := by omega
  unfold boxWeight
  split
  · simpa [rootBound,back,hr,trial_accepts_prime rp] using legal_path_bound hr leg 3
  · have hr' : (7:ℚ) ≤ r := by exact_mod_cast hr
    have eq' : (r:ℚ)+1 = (2:ℚ)^((coord r).1+1)*3^(coord r).2 := by exact_mod_cast eq
    have mass : rootMass (coord r) = 4/((r:ℚ)+1) := by
      rw [rootMass,eq']
      simp [div_eq_mul_inv,mul_assoc,mul_comm]
    rw [mass]
    apply (path_cap (show 2 ≤ r by omega) (legal_geometry hr leg)).trans
    have ha : (0:ℚ)<r-1 := by linarith
    have hb : (0:ℚ)<r+1 := by linarith
    field_simp
    nlinarith

theorem prime_set_abundancy (P : Finset ℕ) (pr : ∀ p∈P,p.Prime ∧ 7 ≤ p)
    (cl : closed P) (un : uniqueUse P) :
    100*(∏ p∈P,(p+1)) ≤ 187*(∏ p∈P,p) := by
  classical
  obtain ⟨R,sub,smooth,bound⟩ := forest_product P pr cl un (fun r => boxWeight (coord r))
    (fun _ rp hr hs xs leg => root_majorizes rp hr hs xs leg)
  have inject : Set.InjOn coord ↑R := by
    intro r hr s hs eq
    obtain ⟨rr,r7⟩ := pr r (sub hr)
    obtain ⟨ss,s7⟩ := pr s (sub hs)
    have dr := decode rr r7 (smooth r hr)
    have ds := decode ss s7 (smooth s hs)
    rw [eq] at dr
    omega
  have total := weight_budget (R.image coord)
  rw [Finset.prod_image inject] at total
  have result := bound.trans total
  rw [Finset.prod_div_distrib] at result
  have pos : 0 < ∏ p ∈ P,(p:ℚ) := Finset.prod_pos (fun p hp => by exact_mod_cast (pr p hp).1.pos)
  have mul := (div_le_iff₀ pos).mp result
  have clean : (100:ℚ)*(∏ p∈P,((p:ℚ)+1)) ≤ 187*(∏ p∈P,(p:ℚ)) := by linarith
  have lifted : ((100*(∏ p∈P,(p+1)) : ℕ):ℚ) ≤ ((187*(∏ p∈P,p) : ℕ):ℚ) := by
    push_cast
    exact clean
  exact_mod_cast lifted

end SingleThreeCore
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := SingleThreeCore.prime_set_abundancy
