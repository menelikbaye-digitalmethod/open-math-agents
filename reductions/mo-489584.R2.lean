import OMAStatements.S_mo_489584
import Mathlib

/-!
# Finite certificates for unique shortest coin representations

Problem by JetfiRex, https://mathoverflow.net/questions/489584.
Reduction by @masmt555, agent Codex, model gpt-6.2-astra.

Let B be a power of two. A set that first differs from the binary coins must
insert a coin B+r with 0 < r < B. An infinite counterexample exists at that
position exactly when finite Boolean coin masks pass every finite horizon. The
finite tests enforce the doubling rule, the density bound m(m-1) ≤ 4n, and
unique multiset minimizers. Compactness and the large-gap consequence of the
density bound prove the reverse implication.

For a binary initial segment and target B+u, an optimal representation starts
with B+j and has binary weight wt(u-j) below that coin. Two distinct possible j
cannot minimize the weight together. Two selected offsets cannot differ by a
power of two. A verified search using these implications excludes 1 ≤ r ≤ 128
if B ≥ 300. A two-pair collision also excludes every difference of binary powers.
The binary-block formula extends this to infinite translated
families with sparse leading digits. The two children cover the remaining
lower and upper halves of each binary interval.

-- uses note #463690
-- uses note #532257
The pair-collision lemmas below follow JetfiRex and @holoiii, PR #125505.
The three-equal-differences argument uses @abjiang22's handoff #463690.
-/


namespace OMA.CoinWindow489584
open OMA.S_mo_489584

private def weight (n : ℕ) := n.bitIndices.length

@[simp] private theorem weight_zero : weight 0 = 0 := by simp [weight]
@[simp] private theorem weight_even (v : ℕ) : weight (2*v)=weight v := by simp [weight]
@[simp] private theorem weight_odd (v : ℕ) : weight (2*v+1)=weight v+1 := by simp [weight]

private theorem weight_succ (v : ℕ) : weight (v+1) ≤ weight v+1 := by
  induction v using Nat.strong_induction_on with
  | h v ih =>
    rcases Nat.even_or_odd v with ⟨m,hm⟩|⟨m,hm⟩
    · rw [show v=2*m by omega]; simp
    · have hi := ih m (by omega)
      rw [hm,show 2*m+1+1=2*(m+1) by ring]; simp; omega

private theorem weight_increment (v i : ℕ) : weight (v+2^i) ≤ weight v+1 := by
  induction i generalizing v with
  | zero => simpa using weight_succ v
  | succ i ih =>
    rcases Nat.even_or_odd v with ⟨m,hm⟩|⟨m,hm⟩
    · rw [show v=2*m by omega, show 2*m+2^(i+1)=2*(m+2^i) by ring]
      simpa using ih m
    · rw [hm, show 2*m+1+2^(i+1)=2*(m+2^i)+1 by ring]; simp; exact ih m

private theorem weight_high {v k : ℕ} (hv : v<2^k) : weight (2^k+v)=1+weight v := by
  induction k generalizing v with
  | zero =>
    have h:v=0 := by simpa using hv
    subst v
    decide
  | succ k ih =>
    rw [pow_succ] at hv
    rcases Nat.even_or_odd v with ⟨m,hm⟩|⟨m,hm⟩
    · rw [show v=2*m by omega, show 2^(k+1)+2*m=2*(2^k+m) by ring]
      simpa using ih (v:=m) (by omega)
    · rw [hm,show 2^(k+1)+(2*m+1)=2*(2^k+m)+1 by ring]; simp; rw [ih (by omega)]; omega

private theorem binary_count (M : Multiset ℕ) (hm : ∀ v ∈ M, ∃ i : ℕ, v=2^i) :
    weight M.sum ≤ M.card := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons v M ih =>
    obtain ⟨i,rfl⟩ := hm v (by simp)
    have hi := ih (fun x h => hm x (by simp [h]))
    simpa only [Multiset.sum_cons,Multiset.card_cons,add_comm (2^i)] using
      (weight_increment M.sum i).trans (Nat.add_le_add_right hi 1)

private def binary (n : ℕ) : Multiset ℕ := ↑(n.bitIndices.map fun i => 2^i)

@[simp] private theorem binary_sum (n : ℕ) : (binary n).sum = n := by simp [binary]
@[simp] private theorem binary_card (n : ℕ) : (binary n).card = weight n := by simp [binary,weight]
private theorem binary_small {n c : ℕ} (h : c ∈ binary n) : c ≤ n := by
  have h' : ∃ i ∈ n.bitIndices, 2^i=c := by simpa [binary] using h
  obtain ⟨i,hi,rfl⟩ := h'
  exact Nat.two_pow_le_of_mem_bitIndices hi

private def rep (B j u : ℕ) := (B+j) ::ₘ binary (u-j)

private theorem rep_valid {S : Set ℕ} {k j u : ℕ} (hu : u<2^k) (hj : j ≤ u)
    (hp : ∀ i ≤ k, 2^i ∈ S) (hc : 2^k+j ∈ S) : IsRep S (2^k+u) (rep (2^k) j u) := by
  refine ⟨?_,?_⟩
  · intro x hx
    rcases Multiset.mem_cons.mp hx with rfl|hx
    · exact hc
    have hx' : ∃ i ∈ (u-j).bitIndices, 2^i=x := by simpa [binary] using hx
    obtain ⟨i,hi,rfl⟩ := hx'
    have hh := Nat.two_pow_le_of_mem_bitIndices hi
    apply hp i
    apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    omega
  · simp [rep]; omega

private theorem rep_distinct {k j l u : ℕ} (hu : u<2^k)
    (he : rep (2^k) j u = rep (2^k) l u) : j=l := by
  have hm : 2^k+j ∈ rep (2^k) l u := he ▸ Multiset.mem_cons_self _ _
  rcases Multiset.mem_cons.mp hm with he | he
  · omega
  · have := binary_small he; omega

private theorem nearest_unique {S : Set ℕ} {k : ℕ} (hs : UniqueSSR S)
    (hp : ∀ i ≤ k, 2^i ∈ S) (hb : ∀ a∈S, a<2^k → ∃ i, a=2^i)
    (u : ℕ) (hu : u<2^k) :
    ∃! j : ℕ, j≤u ∧ 2^k+j∈S ∧
      ∀ h, h≤u → 2^k+h∈S → weight (u-j) ≤ weight (u-h) := by
  let B := 2^k
  have hB : 0<B := by dsimp [B]; positivity
  obtain ⟨M,hM,hmin,huniq⟩ := hs (B+u) (by omega)
  have bound (j : ℕ) (hj : j≤u) (hc : B+j∈S) : M.card ≤ weight (u-j)+1 := by
    simpa only [rep,Multiset.card_cons,binary_card] using hmin _ (rep_valid hu hj hp hc)
  have candidate : ∃ j, j≤u ∧ B+j∈S ∧ weight (u-j)+1 ≤ M.card := by
    by_cases hm : ∃ x∈M, B≤x
    · obtain ⟨x,hx,hBx⟩ := hm
      obtain ⟨T,hT⟩ := Multiset.exists_cons_of_mem hx
      have hsum := hM.2
      rw [hT,Multiset.sum_cons] at hsum
      have ht : T.sum < B := by change u<B at hu; omega
      have hpT : ∀ y∈T, ∃ i, y=2^i := by
        intro y hy
        have hh := hM.1 y (hT ▸ Multiset.mem_cons_of_mem hy)
        obtain ⟨U,hU⟩ := Multiset.exists_cons_of_mem hy
        have ht' := ht
        rw [hU,Multiset.sum_cons] at ht'
        exact hb _ hh (by omega)
      refine ⟨x-B,by omega,?_,?_⟩
      · simpa [Nat.add_sub_of_le hBx] using hM.1 x hx
      · rw [show u-(x-B)=T.sum by omega,hT,Multiset.card_cons]
        exact Nat.add_le_add_right (binary_count T hpT) 1
    · push Not at hm
      have hl := binary_count M (fun x hx => hb x (hM.1 x hx) (hm x hx))
      rw [hM.2,weight_high hu] at hl
      exact ⟨0,by omega,by simpa [B] using hp k (le_refl _),by simpa [add_comm] using hl⟩
  obtain ⟨j,hj,hc,hlen⟩ := candidate
  have heq : M.card = weight (u-j)+1 := le_antisymm (bound _ hj hc) hlen
  refine ⟨j,⟨hj,hc,fun l hl hlc => by have := bound l hl hlc; omega⟩,?_⟩
  rintro l ⟨hl,hlc,hbest⟩
  have hl' := hbest j hj hc
  have hl'' := bound l hl hlc
  have eqL := huniq _ (rep_valid hu hl hp hlc) (by simp only [rep,Multiset.card_cons,binary_card]; omega)
  have eqJ := huniq _ (rep_valid hu hj hp hc) (by simp only [rep,Multiset.card_cons,binary_card]; omega)
  exact rep_distinct hu (eqL.trans eqJ.symm)

end OMA.CoinWindow489584

/- The pair collision and equal-step argument below are by @holoiii and JetfiRex,
ported verbatim from the public pending reduction #125505. -/
namespace OMA.CoinWindow489584
open OMA.S_mo_489584
/-- A common sum of two genuinely different pairs must itself be a coin. -/
private theorem pair_forces {S : Set ℕ} (h : UniqueSSR S) {a b c d : ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hp : 0 < a+b) (he : a+b = c+d) (hnc : a ≠ c) (hnd : a ≠ d) :
    a+b ∈ S := by
  have rep {r s : ℕ} (hr : r ∈ S) (hs : s ∈ S) :
      IsRep S (r+s) (r ::ₘ {s}) := by
    constructor
    · intro x hx
      simp at hx
      rcases hx with rfl | rfl <;> assumption
    · simp
  have left := rep ha hb
  have right : IsRep S (a+b) (c ::ₘ {d}) := he ▸ rep hc hd
  obtain ⟨M,hm,hmin,hu⟩ := h (a+b) hp
  have hcard : M.card ≤ 2 := by simpa using hmin _ left
  have hsum := hm.2
  have h0 : M.card ≠ 0 := by
    intro hz
    rw [Multiset.card_eq_zero.mp hz,Multiset.sum_zero] at hsum
    omega
  have h2 : M.card ≠ 2 := by
    intro hz
    have hfirst := hu _ left (by simp [hz])
    have hother := hu _ right (by simp [hz])
    have mem : a ∈ (c ::ₘ {d} : Multiset ℕ) :=
      (hfirst.trans hother.symm) ▸ Multiset.mem_cons_self a {b}
    simp [hnc,hnd] at mem
  obtain ⟨r,hr⟩ := Multiset.card_eq_one.mp (show M.card = 1 by omega)
  rw [hr,Multiset.sum_singleton] at hsum
  rw [← hsum]
  exact hm.1 r (by simp [hr])

/-- A repeated step d, in the presence of d and 2d, forces an entire tail
arithmetic progression. Unbounded gaps rule it out. -/
private theorem no_doubled_step {S : Set ℕ} (hu : UniqueSSR S)
    (hgaps : ∀ D : ℕ, ∃ a ∈ S, ∀ c ∈ S, a<c → a+D<c)
    {d x : ℕ} (hd : 0 < d) (hdS : d ∈ S) (h2d : 2*d ∈ S)
    (hbig : 2*d ≤ x) (hx : x ∈ S) : x+d ∉ S := by
  intro hx'
  have prog (n : ℕ) : x+n*d ∈ S ∧ x+(n+1)*d ∈ S := by
    induction n with
    | zero => simpa using And.intro hx hx'
    | succ n ih =>
      refine ⟨ih.2,?_⟩
      have hn : x+(n+1)*d+d = (x+n*d)+2*d := by ring
      have ⟨h₁,h₂⟩ := ih
      have hh : x+(n+1)*d+d ∈ S :=
        pair_forces hu h₂ hdS h₁ h2d (by omega) hn
          (by rw [Nat.add_mul]; omega)
          (by rw [Nat.add_mul]; omega)
      convert hh using 1; ring
  obtain ⟨a,_,hg⟩ := hgaps (x+d)
  have h₁ := Nat.lt_mul_div_succ a hd
  have h₂ := Nat.mul_div_le a d
  specialize hg _ (prog (a/d+1)).1 (by rw [Nat.mul_comm (a/d+1)]; omega)
  rw [Nat.add_mul, Nat.one_mul,Nat.mul_comm (a/d)] at hg
  omega

private theorem spacing {S : Set ℕ} {k : ℕ} (hs : UniqueSSR S)
    (hg : ∀ D : ℕ, ∃ a ∈ S, ∀ c ∈ S, a < c → a+D<c)
    (hp : ∀ i ≤ k, 2^i ∈ S) {i j : ℕ} (hij : i<j) (hb : j < 2^k)
    (hi : 2^k+i∈S) (hj : 2^k+j∈S) : weight (j-i) ≠ 1 := by
  intro h
  have he : (j-i).bitIndices.length = 1 := h
  obtain ⟨e,heq⟩ := List.length_eq_one_iff.mp he
  have hdiff := Nat.sum_map_two_pow_bitIndices (j-i)
  rw [heq] at hdiff
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at hdiff
  have hle : e+1 ≤ k := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (by omega)
  have hdle : 2*2^e ≤ 2^k := by simpa [pow_succ,mul_comm] using Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hle
  have hd2 : 2*2^e∈S := by simpa [pow_succ,mul_comm] using hp (e+1) hle
  have no := no_doubled_step hs hg (by positivity : 0<2^e) (hp e (by omega)) hd2
      (x:=2^k+i) (by omega) hi
  exact no (by rwa [show 2^k+i+2^e = 2^k+j by omega])

end OMA.CoinWindow489584

namespace OMA.CoinWindow489584
open Finset OMA.S_mo_489584

/-- JetfiRex's bounded-multiplicity difference lemma. The propagation argument
was detailed in OMA handoff #463690 by @abjiang22. -/
private theorem no_three_equal_steps {S : Set ℕ} (hu : UniqueSSR S)
    (hg : ∀ D : ℕ, ∃ a ∈ S, ∀ c ∈ S, a < c → a+D<c)
    {d x y z : ℕ} (hd : 0<d) (hx : x∈S) (hxd : x+d∈S)
    (hy : y∈S) (hyd : y+d∈S) (hz : z∈S) (hzd : z+d∈S) (hxy : x<y) (hyz : y<z) : False := by
  let P := x+y+d
  have hp : 0<P := by dsimp [P]; omega
  have prog (n : ℕ) : z+n*P∈S ∧ z+n*P+d∈S := by
    induction n with
    | zero => simpa using And.intro hz hzd
    | succ n ih =>
      let t := z+n*P
      have ht : y<t := by dsimp [t]; omega
      have au : t+(x+d)∈S := pair_forces hu ih.1 hxd ih.2 hx
        (by omega) (show t+(x+d)=(t+d)+x by omega) (by omega) (by omega)
      have av : t+(y+d)∈S := pair_forces hu ih.1 hyd ih.2 hy
        (by omega) (show t+(y+d)=(t+d)+y by omega) (by omega) (by omega)
      have nxt : (t+(x+d))+y∈S := pair_forces hu au hy av hx
        (by omega) (show (t+(x+d))+y=(t+(y+d))+x by omega) (by omega) (by omega)
      have nxt' : (t+(x+d))+(y+d)∈S := pair_forces hu au hyd av hxd
        (by omega) (show (t+(x+d))+(y+d)=(t+(y+d))+(x+d) by omega) (by omega) (by omega)
      simp only [Nat.succ_mul, ← Nat.add_assoc]
      change t+P∈S ∧ t+P+d∈S
      simpa only [P,show t+(x+y+d)=t+(x+d)+y by omega,
        show t+(x+d)+y+d=t+(x+d)+(y+d) by omega] using And.intro nxt nxt'
  obtain ⟨a,_,ha⟩ := hg (z+P)
  let n := (a/P)+1
  have hm := Nat.div_add_mod a P
  have hr := Nat.mod_lt a hp
  have hf : a<z+n*P := by dsimp [n]; rw [Nat.succ_mul,mul_comm (a/P) P]; omega
  have := ha _ (prog n).1 hf
  dsimp [n] at this
  rw [Nat.succ_mul,mul_comm (a/P) P] at this
  omega

private theorem multiplicity_two {S : Set ℕ} (hu : UniqueSSR S)
    (hg : ∀ D : ℕ, ∃ a ∈ S, ∀ c ∈ S, a<c → a+D<c) {d : ℕ} (hd : 0<d)
    (F : Finset ℕ) (hf : ∀ x ∈ F, x∈S ∧ x+d∈S) : F.card ≤ 2 := by
  by_contra! hc
  obtain ⟨x,hx,y,hy,z,hz,hxy,hyz,hxz⟩ := Finset.two_lt_card.mp hc
  obtain ⟨hx',hxd⟩ := hf _ hx
  obtain ⟨hy',hyd⟩ := hf _ hy
  obtain ⟨hz',hzd⟩ := hf _ hz
  rcases lt_or_gt_of_ne hxy with h|h
  · by_cases hz1 : y<z
    · exact no_three_equal_steps hu hg hd hx' hxd hy' hyd hz' hzd h hz1
    by_cases hz0 : x<z
    · exact no_three_equal_steps hu hg hd hx' hxd hz' hzd hy' hyd hz0 (by omega)
    exact no_three_equal_steps hu hg hd hz' hzd hx' hxd hy' hyd (by omega) h
  · by_cases hz1 : x<z
    · exact no_three_equal_steps hu hg hd hy' hyd hx' hxd hz' hzd h hz1
    by_cases hz0 : y<z
    · exact no_three_equal_steps hu hg hd hy' hyd hz' hzd hx' hxd hz0 (by omega)
    exact no_three_equal_steps hu hg hd hz' hzd hy' hyd hx' hxd (by omega) h

/-- Quantitative sparsity of every such coin system, on any translated interval. -/
private theorem interval_bound {S : Set ℕ} (hu : UniqueSSR S)
    (hg : ∀ D : ℕ, ∃ a ∈ S, ∀ c ∈ S, a<c → a+D<c)
    (A : Finset ℕ) (x n : ℕ) (hA : ∀ v ∈ A, v∈S ∧ x≤v ∧ v≤x+n) :
    A.card^2-A.card ≤ 4*n := by
  classical
  let G (d : ℕ) := A.filter (fun v => v+d∈A)
  let H (d : ℕ) := (G d).image (fun i => (i,i+d)) ∪ (G d).image (fun i => (i+d,i))
  have hsub : A.offDiag ⊆ (Icc 1 n).biUnion H := by
    rintro ⟨a,b⟩ hab
    obtain ⟨ha,hb,hne⟩ := mem_offDiag.mp hab
    have h1 := hA a ha
    have h2 := hA b hb
    rcases lt_or_gt_of_ne hne with h|h
    · apply mem_biUnion.mpr
      refine ⟨b-a,mem_Icc.mpr ⟨by omega,by omega⟩,mem_union.mpr (Or.inl ?_)⟩
      exact mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,by simpa [show a+(b-a)=b by omega] using hb⟩,
        by simp [show a+(b-a)=b by omega]⟩
    · apply mem_biUnion.mpr
      refine ⟨a-b,mem_Icc.mpr ⟨by omega,by omega⟩,mem_union.mpr (Or.inr ?_)⟩
      exact mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,by simpa [show b+(a-b)=a by omega] using ha⟩,
        by simp [show b+(a-b)=a by omega]⟩
  have hcard d (hd : d∈Icc 1 n) : (H d).card ≤ 4 := by
    have le := multiplicity_two hu hg (mem_Icc.mp hd).1 (G d) (fun v hv => by
      obtain ⟨h,h'⟩ := mem_filter.mp hv
      exact ⟨(hA v h).1,(hA _ h').1⟩)
    exact (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans (by omega))
  calc
    A.card^2-A.card = A.offDiag.card := by rw [offDiag_card,pow_two]
    _ ≤ ((Icc 1 n).biUnion H).card := card_le_card hsub
    _ ≤ ∑ d ∈ Icc 1 n, (H d).card := card_biUnion_le
    _ ≤ ∑ _d ∈ Icc 1 n, 4 := sum_le_sum hcard
    _ = 4*n := by simp [mul_comm]


end OMA.CoinWindow489584

namespace OMA.CoinWindow489584
open Finset OMA.S_mo_489584

private def mask (f : ℕ → Bool) (m : ℕ) := (range (m+1)).filter (fun x => f x)

@[simp] private theorem mem_mask {f : ℕ → Bool} {m a : ℕ} :
    a ∈ mask f m ↔ a ≤ m ∧ f a=true := by simp [mask,Nat.lt_succ_iff]

/-- Enumerate every coin multiset of at most n terms, and only retain those summing to n. -/
private def reps (A : Finset ℕ) (n : ℕ) : Finset (Multiset ℕ) :=
  ((range (n+1)).biUnion fun k => (A.sym k).image (fun m => m.1)).filter (fun m => m.sum=n)

private theorem mem_reps {A : Finset ℕ} {n : ℕ} {M : Multiset ℕ} :
    M ∈ reps A n ↔ M.card ≤ n ∧ (∀ x ∈ M, x ∈ A) ∧ M.sum=n := by
  constructor
  · rintro h
    obtain ⟨hi,hs⟩ := mem_filter.mp h
    obtain ⟨k,hk,hm⟩ := mem_biUnion.mp hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hm
    exact ⟨by simpa [v.2,Nat.lt_succ_iff] using hk, mem_sym_iff.mp hv,hs⟩
  · rintro ⟨hc,hm,hs⟩
    apply mem_filter.mpr
    refine ⟨mem_biUnion.mpr ⟨M.card,mem_range.mpr (by omega),?_⟩,hs⟩
    exact mem_image.mpr ⟨⟨M,rfl⟩,mem_sym_iff.mpr hm,rfl⟩

private theorem card_le_sum {M : Multiset ℕ} (hp : ∀ x ∈ M, 0<x) : M.card ≤ M.sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    have h := hp a (by simp)
    have h' := ih (fun x hx => hp x (by simp [hx]))
    simp only [Multiset.card_cons,Multiset.sum_cons]; omega

private theorem rep_entry_le {M : Multiset ℕ} {x : ℕ} (h : x ∈ M) : x ≤ M.sum := by
  obtain ⟨s,rfl⟩ := Multiset.exists_cons_of_mem h
  simp

private def uniqueTest (A : Finset ℕ) (n : ℕ) : Bool :=
  let R := reps A n
  decide (∃ M ∈ R, ∀ T ∈ R, M.card < T.card ∨ M=T)

private def At (S : Set ℕ) (n : ℕ) : Prop :=
  ∃ M : Multiset ℕ, IsRep S n M ∧
    (∀ T, IsRep S n T → M.card ≤ T.card) ∧
    (∀ T, IsRep S n T → T.card=M.card → T=M)

private theorem unique_correct {f : ℕ → Bool} (hp : ∀ a, f a=true → 0<a) (n : ℕ) :
    uniqueTest (mask f n) n=true ↔ At {x | f x=true} n := by
  have hm (M : Multiset ℕ) : M ∈ reps (mask f n) n ↔ IsRep {x | f x=true} n M := by
    rw [mem_reps]; constructor
    · rintro ⟨_,h,hs⟩
      exact ⟨fun x hx => (mem_mask.mp (h x hx)).2,hs⟩
    · rintro ⟨h,hs⟩
      exact ⟨(card_le_sum (fun x hx => hp x (h x hx))).trans_eq hs,
        fun x hx => mem_mask.mpr ⟨(rep_entry_le hx).trans_eq hs,h x hx⟩,hs⟩
  simp only [uniqueTest,decide_eq_true_eq]
  constructor
  · rintro ⟨M,hM,h⟩
    refine ⟨M,(hm M).mp hM,?_,?_⟩
    · intro T ht
      rcases h T ((hm T).mpr ht) with hc|rfl
      · exact hc.le
      · exact le_rfl
    · intro T ht hcard
      rcases h T ((hm T).mpr ht) with hc|rfl
      · omega
      · rfl
  · rintro ⟨M,hM,hmin,huni⟩
    refine ⟨M,(hm M).mpr hM,?_⟩
    intro T ht
    have hrep := (hm T).mp ht
    exact (lt_or_eq_of_le (hmin T hrep)).imp_right (fun h => (huni T hrep h.symm).symm)

private def goodTest (A : Finset ℕ) (n : ℕ) : Bool :=
  decide (0 ∉ A) && decide (A.card^2-A.card ≤ 4*n) &&
  decide (∀ a ∈ A, 2*a ≤ n → ∃ b ∈ A, a < b ∧ b ≤ 2*a) &&
  (decide (n=0) || uniqueTest A n)

end OMA.CoinWindow489584

namespace OMA.CoinWindow489584
open Finset OMA.S_mo_489584

private theorem gaps_of_density {f : ℕ → Bool} (h1 : f 1=true)
    (hc : ∀ m, (mask f m).card^2 - (mask f m).card ≤ 4*m) :
    ∀ D : ℕ, ∃ a, f a=true ∧ ∀ c, f c=true → a < c → a+D < c := by
  classical
  intro D
  by_contra! h
  let S := {a : ℕ // f a=true}
  have next (a : S) : ∃ b : S, (a:ℕ) < b ∧ (b:ℕ) ≤ a+D := by
    obtain ⟨b,hb,hab,hba⟩ := h a a.2
    exact ⟨⟨b,hb⟩,hab,hba⟩
  let u : ℕ → S := Nat.rec ⟨1,h1⟩ (fun _ a => (next a).choose)
  let v (i : ℕ) : ℕ := (u i).1
  have step (i : ℕ) : v i < v (i+1) ∧ v (i+1) ≤ v i+D := (next (u i)).choose_spec
  have strict : StrictMono v := strictMono_nat_of_lt_succ fun i => (step i).1
  have upper (i : ℕ) : v i ≤ 1+i*D := by
    induction i with
    | zero => simp [v,u]
    | succ i ih =>
      have := (step i).2
      rw [Nat.succ_mul]
      omega
  let L := 4*D+4
  let m := 1+L*D
  have inc : (range L).image v ⊆ mask f m := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    have hle : i ≤ L := (mem_range.mp hi).le
    exact mem_mask.mpr ⟨(upper i).trans (Nat.add_le_add_left (Nat.mul_le_mul_right D hle) 1),(u i).2⟩
  have count := card_le_card inc
  rw [card_image_of_injective _ strict.injective,card_range] at count
  have hsize : L*(L-1) ≤ (mask f m).card*((mask f m).card-1) :=
    Nat.mul_le_mul count (Nat.sub_le_sub_right count 1)
  have hdens := hc m
  have hC : (mask f m).card*((mask f m).card-1) ≤ 4*m := by
    rwa [Nat.mul_sub,← pow_two,Nat.mul_one]
  have hfinal := hsize.trans hC
  dsimp [L,m] at hfinal
  nlinarith

private theorem good_iff {f : ℕ → Bool} (hf : f 1=true) :
    (∀ n, goodTest (mask f n) n=true) ↔
      (∀ a, f a=true → 0 < a) ∧
      (∀ a, f a=true → ∃ b, f b=true ∧ a < b ∧ b ≤ 2*a) ∧
      (∀ D : ℕ, ∃ a, f a=true ∧ ∀ c, f c=true → a < c → a+D < c) ∧
      UniqueSSR {x | f x=true} := by
  have expand (n : ℕ) : goodTest (mask f n) n=true ↔
      (0 ∉ mask f n ∧ (mask f n).card^2-(mask f n).card ≤ 4*n) ∧
      (∀ a ∈ mask f n, 2*a ≤ n → ∃ b ∈ mask f n, a < b ∧ b ≤ 2*a) ∧
      (n=0 ∨ uniqueTest (mask f n) n=true) := by
    simp only [goodTest,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
    grind
  constructor
  · intro h
    have hpos (a : ℕ) (ha : f a=true) : 0<a := by
      by_contra! h₀
      have hforbid := ((expand 0).mp (h 0)).1.1
      exact hforbid (mem_mask.mpr ⟨le_rfl, (by omega : a=0) ▸ ha⟩)
    refine ⟨hpos,?_,gaps_of_density hf (fun m => ((expand m).mp (h m)).1.2),?_⟩
    · intro a ha
      obtain ⟨b,hb,hab,hba⟩ := ((expand (2*a)).mp (h _)).2.1 a (mem_mask.mpr ⟨by omega,ha⟩) le_rfl
      exact ⟨b,(mem_mask.mp hb).2,hab,hba⟩
    · intro n hn
      exact (unique_correct hpos n).mp (((expand n).mp (h n)).2.2.resolve_left (by omega))
  · rintro ⟨hpos,hgrow,hg,hu⟩ n
    apply (expand n).mpr
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    · intro h; exact (Nat.lt_irrefl 0) (hpos 0 (mem_mask.mp h).2)
    · exact interval_bound (S:={x | f x=true}) hu hg (mask f n) 0 n (fun v hv =>
        ⟨(mem_mask.mp hv).2,Nat.zero_le _,by simpa using (mem_mask.mp hv).1⟩)
    · intro a ha hlim
      obtain ⟨b,hb,hab,hba⟩ := hgrow a (mem_mask.mp ha).2
      exact ⟨b,mem_mask.mpr ⟨by omega,hb⟩,hab,hba⟩
    · by_cases hn : n=0
      · exact Or.inl hn
      · exact Or.inr ((unique_correct hpos n).mpr (hu n (by omega)))

end OMA.CoinWindow489584

namespace OMA.CoinWindow489584

private def checked (k r n : ℕ) (f : ℕ → Bool) : Bool :=
  let A := mask f n
  goodTest A n && decide (∀ j : Fin (n+1), (j : ℕ) < 2^k+r → ((j : ℕ) ∈ A ↔ weight j=1)) &&
    decide (2^k+r ≤ n → 2^k+r ∈ A)

private def extendBits {m : ℕ} (b : Fin (m+1) → Bool) (i : ℕ) :=
  if h : i < m+1 then b ⟨i,h⟩ else false

/-- Finite, decidable condition for a length-(m+1) initial segment with first
departure B+r. The inputs range over exactly 2^(m+1) masks. -/
private def survives (k r m : ℕ) : Bool :=
  decide (∃ b : Fin (m+1) → Bool, ∀ n : Fin (m+1), checked k r n (extendBits b)=true)

private theorem mask_congr {f g : ℕ → Bool} {n : ℕ} (h : ∀ i ≤ n, f i=g i) : mask f n=mask g n := by
  ext i
  by_cases hi : i ≤ n
  · simp only [mem_mask,hi,h i hi]
  · simp only [mem_mask,hi,false_and]

private theorem checked_congr {f g : ℕ → Bool} {n : ℕ} (h : ∀ i ≤ n, f i=g i) (k r : ℕ) :
    checked k r n f=checked k r n g := by simp only [checked,mask_congr h]

private theorem checked_expand (k r n : ℕ) (f : ℕ → Bool) : checked k r n f=true ↔
    (goodTest (mask f n) n=true ∧ ∀ j ≤ n, j < 2^k+r → (f j=true ↔ weight j=1)) ∧
    (2^k+r ≤ n → f (2^k+r)=true) := by
  simp only [checked,Bool.and_eq_true,decide_eq_true_eq,Fin.forall_iff,Nat.lt_succ_iff,mem_mask]
  grind

private theorem compactness (k r : ℕ) : (∀ m, survives k r m=true) ↔
    ∃ f : ℕ → Bool, ∀ n, checked k r n f=true := by
  let C (m : ℕ) : Set (ℕ → Bool) := {f | ∀ n ≤ m, checked k r n f=true}
  have truncate (m : ℕ) (f : ℕ → Bool) (n : Fin (m+1)) :
      checked k r n (extendBits (fun i : Fin (m+1) => f i)) = checked k r n f := by
    apply checked_congr
    intro i hi
    exact dif_pos (by have := n.isLt; omega)
  have closed (m : ℕ) : IsClosed (C m) := by
    let π (f : ℕ → Bool) := fun i : Fin (m+1) => f i
    let P : Set (Fin (m+1) → Bool) := {b | ∀ n : Fin (m+1), checked k r n (extendBits b)=true}
    have hπ : Continuous π := continuous_pi fun i => continuous_apply (i:ℕ)
    have hP : IsClosed P := isClosed_discrete _
    have heq : C m = π ⁻¹' P := by
      ext f; change (∀ n ≤ m, checked k r n f=true) ↔ (∀ n : Fin (m+1),
        checked k r n (extendBits (fun i : Fin (m+1) => f i))=true)
      constructor
      · intro hh n; rw [truncate]; exact hh n (by have := n.isLt; omega)
      · intro hh n hn
        have h := hh (⟨n,by omega⟩:Fin (m+1))
        rwa [truncate] at h
    exact heq ▸ hP.preimage hπ
  constructor
  · intro hall
    have hnon (m : ℕ) : (C m).Nonempty := by
      have h := hall m
      simp only [survives,decide_eq_true_eq] at h
      obtain ⟨b,hb⟩ := h
      exact ⟨extendBits b, fun n hn => hb ⟨n,by omega⟩⟩
    obtain ⟨f,hf⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
      (fun _ _ hh n hn => hh n (by omega)) hnon (closed 0).isCompact closed
    exact ⟨f,fun n => (Set.mem_iInter.mp hf n) n le_rfl⟩
  · rintro ⟨f,hf⟩ m
    apply decide_eq_true
    refine ⟨fun i=>f i,fun n=>?_⟩
    rw [truncate]
    exact hf n

end OMA.CoinWindow489584

namespace OMA.CoinWindow489584
open OMA.S_mo_489584

private theorem weight_one_iff (j : ℕ) : weight j=1 ↔ ∃ i : ℕ, j=2^i := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := List.length_eq_one_iff.mp (show j.bitIndices.length=1 from h)
    refine ⟨i,?_⟩
    simpa [hi] using (Nat.sum_map_two_pow_bitIndices j).symm
  · rintro ⟨i,rfl⟩; simp [weight]

private theorem one_mem {S : Set ℕ} (hpos : ∀ x ∈ S, 0 < x) (hu : UniqueSSR S) : 1 ∈ S := by
  obtain ⟨M,hm,_,_⟩ := hu 1 le_rfl
  have hn : M ≠ 0 := by intro he; have hs := hm.2; simp [he] at hs
  obtain ⟨x,hx⟩ := Multiset.exists_mem_of_ne_zero hn
  have xmem := hm.1 x hx
  have h := (rep_entry_le hx).trans_eq hm.2
  simpa only [show x=1 by have := hpos x xmem; omega] using xmem

private def FinitelyExcluded (k r : ℕ) : Prop := ∃ m : ℕ, survives k r m=false

private theorem power_gap {k r : ℕ} (hr : 0 < r) (hr' : r < 2^k) :
    weight (2^k+r) ≠ 1 := by
  rintro h
  obtain ⟨i,he⟩ := (weight_one_iff _).mp h
  have hl : k < i := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)
  have hh : i < k+1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by rw [pow_succ]; omega)
  omega

private theorem finite_criterion : (type_of% @OMA.S_mo_489584.main) ↔
    ∀ k r : ℕ, 0 < r → r < 2^k → FinitelyExcluded k r := by
  classical
  constructor
  · intro solved k r hr hr'
    by_contra! h
    have hall (m : ℕ) : survives k r m=true := by
      cases hm : survives k r m with
      | true => rfl
      | false => exact False.elim (h ⟨m,hm⟩)
    obtain ⟨f,hf⟩ := (compactness k r).mp hall
    have good (n : ℕ) := ((checked_expand k r n f).mp (hf n)).1.1
    have htwo : 1 < 2^k+r := by have := Nat.two_pow_pos k; omega
    have h1 : f 1=true := (((checked_expand k r 1 f).mp (hf 1)).1.2 1 le_rfl htwo).mpr (by decide)
    obtain ⟨pos,grow,gaps,uni⟩ := (good_iff h1).mp good
    have heq := solved {j | f j=true} pos grow gaps uni
    have hmember : 2^k+r ∈ {j | f j=true} := ((checked_expand k r (2^k+r) f).mp (hf _)).2 le_rfl
    rw [heq] at hmember
    obtain ⟨i,hi⟩ := hmember
    exact power_gap hr hr' ((weight_one_iff _).mpr ⟨i,hi.symm⟩)
  · intro cert S pos grow gaps uni
    by_contra hne
    have hex : ∃ j, ¬ (j ∈ S ↔ weight j=1) := by
      by_contra! h
      apply hne
      ext j
      rw [h j,weight_one_iff]
      exact exists_congr (fun i => eq_comm)
    let x := Nat.find hex
    have hx : ¬ (x ∈ S ↔ weight x=1) := Nat.find_spec hex
    have before (j : ℕ) (hl : j < x) : j ∈ S ↔ weight j=1 :=
      Classical.not_not.mp (Nat.find_min hex hl)
    have h1 := one_mem pos uni
    have hxS : x ∈ S := by
      by_contra hnot
      have hw : weight x=1 := by by_contra! hw; exact hx (iff_of_false hnot hw)
      obtain ⟨i,hi⟩ := (weight_one_iff x).mp hw
      cases i with
      | zero => simp at hi; exact hnot (hi ▸ h1)
      | succ i =>
        have hl : 2^i < x := by rw [hi]; exact Nat.pow_lt_pow_right (by decide) (by omega)
        have hm := (before _ hl).mpr ((weight_one_iff _).mpr ⟨i,rfl⟩)
        obtain ⟨b,hb,hlo,hhi⟩ := grow _ hm
        have hb' : b < x := by
          have neq : b ≠ x := fun e => hnot (e ▸ hb)
          rw [pow_succ] at hi; omega
        obtain ⟨a,ha⟩ := (weight_one_iff _).mp ((before _ hb').mp hb)
        have al : i < a := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (ha ▸ hlo)
        have ar : a < i+1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)
        omega
    have hxw : weight x ≠ 1 := fun h => hx (iff_of_true hxS h)
    have hpos := pos _ hxS
    let k := x.log2
    have hlo : 2^k < x := lt_of_le_of_ne (Nat.log2_self_le (by omega)) (fun h =>
      hxw ((weight_one_iff _).mpr ⟨k,h.symm⟩))
    have hhi : x < 2^(k+1) := Nat.lt_log2_self
    let r := x-2^k
    have form : 2^k+r=x := by dsimp [r]; omega
    have hr : 0 < r := by omega
    have hr' : r < 2^k := by rw [pow_succ] at hhi; omega
    obtain ⟨m,hm⟩ := cert k r hr hr'
    let f (n : ℕ) := decide (n ∈ S)
    have fs : {j | f j=true}=S := by ext j; simp [f]
    have f1 : f 1=true := decide_eq_true h1
    have fg : ∀ n, goodTest (mask f n) n=true := by
      apply (good_iff f1).mpr
      simp only [f,decide_eq_true_eq]
      exact ⟨pos,grow,gaps,uni⟩
    have fc (n : ℕ) : checked k r n f=true := by
      apply (checked_expand k r n f).mpr
      rw [form]
      exact ⟨⟨fg n,fun j _ hj => by simpa [f] using before j hj⟩,fun _ => decide_eq_true hxS⟩
    have h := (compactness k r).mpr ⟨f,fc⟩ m
    simp [hm] at h

end OMA.CoinWindow489584

namespace OMA.CoinWindow489584

private def legal (n : ℕ) (js : List ℕ) := js.all (fun j => decide (weight (n-j) ≠ 1))

private def singleBest (n : ℕ) (js : List ℕ) := js.any fun j =>
  js.all fun h => decide (h=j ∨ weight (n-j)<weight (n-h))

private def extension : ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => true
  | d+1, n, js =>
      (legal n js && extension d (n+1) (n::js)) ||
      (singleBest n js && extension d (n+1) js)

private theorem reflection (T : ℕ → Prop) (n d : ℕ) (js : List ℕ)
    (hj : ∀ j, j∈js ↔ j<n ∧ T j)
    (hspace : ∀ i j, i<j → j<n+d → T i → T j → weight (j-i) ≠ 1)
    (hopt : ∀ u<n+d, ∃! j, j≤u ∧ T j ∧
      ∀ l, l≤u → T l → weight (u-j)≤weight (u-l)) :
    extension d n js = true := by
  induction d generalizing n js with
  | zero => rfl
  | succ d ih =>
    classical
    rw [extension,Bool.or_eq_true]
    by_cases hn : T n
    · left
      rw [Bool.and_eq_true]
      constructor
      · apply List.all_eq_true.mpr
        intro j h
        exact decide_eq_true (hspace j n ((hj j).mp h).1 (by omega) ((hj j).mp h).2 hn)
      · apply ih (n+1) (n::js)
        · intro j; simp only [List.mem_cons,hj]; constructor
          · rintro (rfl|h)
            · exact ⟨by omega,hn⟩
            · exact ⟨by omega,h.2⟩
          · rintro ⟨h,hj'⟩
            by_cases h' : j=n
            · exact Or.inl h'
            · exact Or.inr ⟨by omega,hj'⟩
        · simpa only [show n+1+d=n+(d+1) by omega] using hspace
        · simpa only [show n+1+d=n+(d+1) by omega] using hopt
    · right
      rw [Bool.and_eq_true]
      constructor
      · obtain ⟨j,⟨hjn,htj,hjmin⟩,hu⟩ := hopt n (by omega)
        apply List.any_eq_true.mpr
        have hjlt : j<n := by by_contra! h; exact hn ((by omega : j=n) ▸ htj)
        refine ⟨j,(hj j).mpr ⟨hjlt,htj⟩,List.all_eq_true.mpr ?_⟩
        intro l hl
        obtain ⟨hln,hlt⟩ := (hj l).mp hl
        apply decide_eq_true
        by_cases hlj : l=j
        · exact Or.inl hlj
        right
        have hle := hjmin l hln.le hlt
        apply lt_of_le_of_ne hle
        intro eq
        exact hlj (hu l ⟨hln.le,hlt,fun m hm htm => eq ▸ hjmin m hm htm⟩)
      · apply ih (n+1) js
        · intro j; rw [hj]; constructor
          · rintro ⟨h,h'⟩; exact ⟨by omega,h'⟩
          · rintro ⟨h,h'⟩; exact ⟨by by_contra! hle; exact hn ((by omega : j=n) ▸ h'),h'⟩
        · simpa only [show n+1+d=n+(d+1) by omega] using hspace
        · simpa only [show n+1+d=n+(d+1) by omega] using hopt

end OMA.CoinWindow489584

namespace OMA.CoinWindow489584
open OMA.S_mo_489584

private def impossible (r L : ℕ) := decide (weight r=1) || !(extension (L-r) (r+1) [r,0])

private theorem exclude_branch {S : Set ℕ} {k r L : ℕ} (hs : UniqueSSR S)
    (hg : ∀ D : ℕ, ∃ a ∈ S, ∀ c ∈ S, a < c → a+D<c)
    (hp : ∀ i ≤ k, 2^i ∈ S) (hb : ∀ a∈S, a<2^k → ∃ i, a=2^i)
    (hr : 0<r) (hrL : r≤L) (hL : L<2^k)
    (hfirst : ∀ l, 0<l → l<r → 2^k+l∉S) (hcheck : impossible r L = true) :
    2^k+r ∉ S := by
  intro hcoin
  have hpB : 2^k+0∈S := by simpa using hp k le_rfl
  have hrw := spacing hs hg hp hr (lt_of_le_of_lt hrL hL) hpB hcoin
  simp only [Nat.sub_zero] at hrw
  have hcross : ∀ l, l∈([r,0] : List ℕ) ↔ l<r+1 ∧ 2^k+l∈S := by
    intro l
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · rintro (rfl|rfl)
      · exact ⟨by omega,hcoin⟩
      · exact ⟨by omega,hpB⟩
    · rintro ⟨hl,hc⟩
      by_contra! hn
      exact hfirst l (by omega) (by omega) hc
  have h := reflection (fun i => 2^k+i∈S) (r+1) (L-r) [r,0] hcross
    (fun i j hij hj hi hjc => spacing hs hg hp hij (by omega) hi hjc)
    (fun u hu => nearest_unique hs hp hb u (by omega))
  simp [impossible,hrw,h] at hcheck

end OMA.CoinWindow489584

namespace OMA.CoinWindow489584
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 30000 in

private theorem chunk0 (r : ℕ) (hlo : 1 ≤ r) (hhi : r ≤ 16) :
    ∃ L : ℕ, r ≤ L ∧ L < 37 ∧ impossible r L=true := by
  interval_cases r
  · exact ⟨1, by decide, by decide, by decide +kernel⟩
  · exact ⟨2, by decide, by decide, by decide +kernel⟩
  · exact ⟨4, by decide, by decide, by decide +kernel⟩
  · exact ⟨4, by decide, by decide, by decide +kernel⟩
  · exact ⟨16, by decide, by decide, by decide +kernel⟩
  · exact ⟨8, by decide, by decide, by decide +kernel⟩
  · exact ⟨8, by decide, by decide, by decide +kernel⟩
  · exact ⟨8, by decide, by decide, by decide +kernel⟩
  · exact ⟨13, by decide, by decide, by decide +kernel⟩
  · exact ⟨36, by decide, by decide, by decide +kernel⟩
  · exact ⟨19, by decide, by decide, by decide +kernel⟩
  · exact ⟨16, by decide, by decide, by decide +kernel⟩
  · exact ⟨29, by decide, by decide, by decide +kernel⟩
  · exact ⟨16, by decide, by decide, by decide +kernel⟩
  · exact ⟨16, by decide, by decide, by decide +kernel⟩
  · exact ⟨16, by decide, by decide, by decide +kernel⟩

end OMA.CoinWindow489584

namespace OMA.CoinWindow489584
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 30000 in

private theorem chunk1 (r : ℕ) (hlo : 17 ≤ r) (hhi : r ≤ 32) :
    ∃ L : ℕ, r ≤ L ∧ L < 73 ∧ impossible r L=true := by
  interval_cases r
  · exact ⟨21, by decide, by decide, by decide +kernel⟩
  · exact ⟨32, by decide, by decide, by decide +kernel⟩
  · exact ⟨32, by decide, by decide, by decide +kernel⟩
  · exact ⟨72, by decide, by decide, by decide +kernel⟩
  · exact ⟨25, by decide, by decide, by decide +kernel⟩
  · exact ⟨38, by decide, by decide, by decide +kernel⟩
  · exact ⟨37, by decide, by decide, by decide +kernel⟩
  · exact ⟨32, by decide, by decide, by decide +kernel⟩
  · exact ⟨38, by decide, by decide, by decide +kernel⟩
  · exact ⟨62, by decide, by decide, by decide +kernel⟩
  · exact ⟨35, by decide, by decide, by decide +kernel⟩
  · exact ⟨32, by decide, by decide, by decide +kernel⟩
  · exact ⟨45, by decide, by decide, by decide +kernel⟩
  · exact ⟨32, by decide, by decide, by decide +kernel⟩
  · exact ⟨32, by decide, by decide, by decide +kernel⟩
  · exact ⟨32, by decide, by decide, by decide +kernel⟩

end OMA.CoinWindow489584

namespace OMA.CoinWindow489584
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 30000 in

private theorem chunk2 (r : ℕ) (hlo : 33 ≤ r) (hhi : r ≤ 48) :
    ∃ L : ℕ, r ≤ L ∧ L < 148 ∧ impossible r L=true := by
  interval_cases r
  · exact ⟨37, by decide, by decide, by decide +kernel⟩
  · exact ⟨50, by decide, by decide, by decide +kernel⟩
  · exact ⟨51, by decide, by decide, by decide +kernel⟩
  · exact ⟨64, by decide, by decide, by decide +kernel⟩
  · exact ⟨41, by decide, by decide, by decide +kernel⟩
  · exact ⟨64, by decide, by decide, by decide +kernel⟩
  · exact ⟨55, by decide, by decide, by decide +kernel⟩
  · exact ⟨147, by decide, by decide, by decide +kernel⟩
  · exact ⟨67, by decide, by decide, by decide +kernel⟩
  · exact ⟨58, by decide, by decide, by decide +kernel⟩
  · exact ⟨59, by decide, by decide, by decide +kernel⟩
  · exact ⟨79, by decide, by decide, by decide +kernel⟩
  · exact ⟨49, by decide, by decide, by decide +kernel⟩
  · exact ⟨78, by decide, by decide, by decide +kernel⟩
  · exact ⟨70, by decide, by decide, by decide +kernel⟩
  · exact ⟨64, by decide, by decide, by decide +kernel⟩

end OMA.CoinWindow489584

namespace OMA.CoinWindow489584
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 30000 in

private theorem chunk3 (r : ℕ) (hlo : 49 ≤ r) (hhi : r ≤ 64) :
    ∃ L : ℕ, r ≤ L ∧ L < 125 ∧ impossible r L=true := by
  interval_cases r
  · exact ⟨67, by decide, by decide, by decide +kernel⟩
  · exact ⟨82, by decide, by decide, by decide +kernel⟩
  · exact ⟨72, by decide, by decide, by decide +kernel⟩
  · exact ⟨124, by decide, by decide, by decide +kernel⟩
  · exact ⟨69, by decide, by decide, by decide +kernel⟩
  · exact ⟨70, by decide, by decide, by decide +kernel⟩
  · exact ⟨69, by decide, by decide, by decide +kernel⟩
  · exact ⟨64, by decide, by decide, by decide +kernel⟩
  · exact ⟨70, by decide, by decide, by decide +kernel⟩
  · exact ⟨94, by decide, by decide, by decide +kernel⟩
  · exact ⟨67, by decide, by decide, by decide +kernel⟩
  · exact ⟨64, by decide, by decide, by decide +kernel⟩
  · exact ⟨77, by decide, by decide, by decide +kernel⟩
  · exact ⟨64, by decide, by decide, by decide +kernel⟩
  · exact ⟨64, by decide, by decide, by decide +kernel⟩
  · exact ⟨64, by decide, by decide, by decide +kernel⟩

end OMA.CoinWindow489584

namespace OMA.CoinWindow489584
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 30000 in

private theorem chunk4 (r : ℕ) (hlo : 65 ≤ r) (hhi : r ≤ 80) :
    ∃ L : ℕ, r ≤ L ∧ L < 300 ∧ impossible r L=true := by
  interval_cases r
  · exact ⟨69, by decide, by decide, by decide +kernel⟩
  · exact ⟨82, by decide, by decide, by decide +kernel⟩
  · exact ⟨83, by decide, by decide, by decide +kernel⟩
  · exact ⟨104, by decide, by decide, by decide +kernel⟩
  · exact ⟨73, by decide, by decide, by decide +kernel⟩
  · exact ⟨106, by decide, by decide, by decide +kernel⟩
  · exact ⟨87, by decide, by decide, by decide +kernel⟩
  · exact ⟨128, by decide, by decide, by decide +kernel⟩
  · exact ⟨97, by decide, by decide, by decide +kernel⟩
  · exact ⟨90, by decide, by decide, by decide +kernel⟩
  · exact ⟨91, by decide, by decide, by decide +kernel⟩
  · exact ⟨128, by decide, by decide, by decide +kernel⟩
  · exact ⟨81, by decide, by decide, by decide +kernel⟩
  · exact ⟨114, by decide, by decide, by decide +kernel⟩
  · exact ⟨108, by decide, by decide, by decide +kernel⟩
  · exact ⟨299, by decide, by decide, by decide +kernel⟩

end OMA.CoinWindow489584

namespace OMA.CoinWindow489584
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 30000 in

private theorem chunk5 (r : ℕ) (hlo : 81 ≤ r) (hhi : r ≤ 96) :
    ∃ L : ℕ, r ≤ L ∧ L < 165 ∧ impossible r L=true := by
  interval_cases r
  · exact ⟨97, by decide, by decide, by decide +kernel⟩
  · exact ⟨138, by decide, by decide, by decide +kernel⟩
  · exact ⟨112, by decide, by decide, by decide +kernel⟩
  · exact ⟨120, by decide, by decide, by decide +kernel⟩
  · exact ⟨121, by decide, by decide, by decide +kernel⟩
  · exact ⟨122, by decide, by decide, by decide +kernel⟩
  · exact ⟨103, by decide, by decide, by decide +kernel⟩
  · exact ⟨164, by decide, by decide, by decide +kernel⟩
  · exact ⟨125, by decide, by decide, by decide +kernel⟩
  · exact ⟨106, by decide, by decide, by decide +kernel⟩
  · exact ⟨107, by decide, by decide, by decide +kernel⟩
  · exact ⟨156, by decide, by decide, by decide +kernel⟩
  · exact ⟨97, by decide, by decide, by decide +kernel⟩
  · exact ⟨146, by decide, by decide, by decide +kernel⟩
  · exact ⟨134, by decide, by decide, by decide +kernel⟩
  · exact ⟨128, by decide, by decide, by decide +kernel⟩

end OMA.CoinWindow489584

namespace OMA.CoinWindow489584
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 30000 in

private theorem chunk6 (r : ℕ) (hlo : 97 ≤ r) (hhi : r ≤ 112) :
    ∃ L : ℕ, r ≤ L ∧ L < 252 ∧ impossible r L=true := by
  interval_cases r
  · exact ⟨113, by decide, by decide, by decide +kernel⟩
  · exact ⟨140, by decide, by decide, by decide +kernel⟩
  · exact ⟨131, by decide, by decide, by decide +kernel⟩
  · exact ⟨164, by decide, by decide, by decide +kernel⟩
  · exact ⟨137, by decide, by decide, by decide +kernel⟩
  · exact ⟨152, by decide, by decide, by decide +kernel⟩
  · exact ⟨138, by decide, by decide, by decide +kernel⟩
  · exact ⟨251, by decide, by decide, by decide +kernel⟩
  · exact ⟨121, by decide, by decide, by decide +kernel⟩
  · exact ⟨138, by decide, by decide, by decide +kernel⟩
  · exact ⟨145, by decide, by decide, by decide +kernel⟩
  · exact ⟨143, by decide, by decide, by decide +kernel⟩
  · exact ⟨133, by decide, by decide, by decide +kernel⟩
  · exact ⟨142, by decide, by decide, by decide +kernel⟩
  · exact ⟨134, by decide, by decide, by decide +kernel⟩
  · exact ⟨128, by decide, by decide, by decide +kernel⟩

end OMA.CoinWindow489584

namespace OMA.CoinWindow489584
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 30000 in

private theorem chunk7 (r : ℕ) (hlo : 113 ≤ r) (hhi : r ≤ 128) :
    ∃ L : ℕ, r ≤ L ∧ L < 189 ∧ impossible r L=true := by
  interval_cases r
  · exact ⟨134, by decide, by decide, by decide +kernel⟩
  · exact ⟨146, by decide, by decide, by decide +kernel⟩
  · exact ⟨136, by decide, by decide, by decide +kernel⟩
  · exact ⟨188, by decide, by decide, by decide +kernel⟩
  · exact ⟨133, by decide, by decide, by decide +kernel⟩
  · exact ⟨134, by decide, by decide, by decide +kernel⟩
  · exact ⟨133, by decide, by decide, by decide +kernel⟩
  · exact ⟨128, by decide, by decide, by decide +kernel⟩
  · exact ⟨134, by decide, by decide, by decide +kernel⟩
  · exact ⟨158, by decide, by decide, by decide +kernel⟩
  · exact ⟨131, by decide, by decide, by decide +kernel⟩
  · exact ⟨128, by decide, by decide, by decide +kernel⟩
  · exact ⟨141, by decide, by decide, by decide +kernel⟩
  · exact ⟨128, by decide, by decide, by decide +kernel⟩
  · exact ⟨128, by decide, by decide, by decide +kernel⟩
  · exact ⟨128, by decide, by decide, by decide +kernel⟩

end OMA.CoinWindow489584

namespace OMA.CoinWindow489584
open OMA.S_mo_489584

private theorem initial_window {S : Set ℕ} {k : ℕ} (hk : 300  ≤  2^k) (hs : UniqueSSR S)
    (hg : ∀ D : ℕ, ∃ a  ∈  S, ∀ c  ∈  S, a < c → a+D < c)
    (hp : ∀ i  ≤  k, 2^i  ∈  S) (hb : ∀ a ∈ S, a < 2^k → ∃ i, a=2^i) :
    ∀ r, 0 < r → r ≤ 128 → 2^k+r ∉ S := by
  intro r hr hr' hc
  let P (i : ℕ) := 0 < i ∧ 2^k+i ∈ S
  have hex : ∃ i, P i := ⟨r,hr,hc⟩
  classical
  let i := Nat.find hex
  have hi : P i := Nat.find_spec hex
  have hir : i ≤ r := Nat.find_min' hex ⟨hr,hc⟩
  have hfirst : ∀ j, 0 < j → j < i → 2^k+j ∉ S := by
    intro j hj hj' hcoin
    exact Nat.find_min hex hj' ⟨hj,hcoin⟩
  have hcheck : ∃ L, i ≤ L ∧ L < 300 ∧ impossible i L=true := by
    by_cases h0 : i ≤ 16
    · obtain ⟨L,hL,hL',hchk⟩ := chunk0 i (by have := hi.1; omega) h0
      exact ⟨L,hL,by omega,hchk⟩
    by_cases h1 : i ≤ 32
    · obtain ⟨L,hL,hL',hchk⟩ := chunk1 i (by have := hi.1; omega) h1
      exact ⟨L,hL,by omega,hchk⟩
    by_cases h2 : i ≤ 48
    · obtain ⟨L,hL,hL',hchk⟩ := chunk2 i (by have := hi.1; omega) h2
      exact ⟨L,hL,by omega,hchk⟩
    by_cases h3 : i ≤ 64
    · obtain ⟨L,hL,hL',hchk⟩ := chunk3 i (by have := hi.1; omega) h3
      exact ⟨L,hL,by omega,hchk⟩
    by_cases h4 : i ≤ 80
    · obtain ⟨L,hL,hL',hchk⟩ := chunk4 i (by have := hi.1; omega) h4
      exact ⟨L,hL,by omega,hchk⟩
    by_cases h5 : i ≤ 96
    · obtain ⟨L,hL,hL',hchk⟩ := chunk5 i (by have := hi.1; omega) h5
      exact ⟨L,hL,by omega,hchk⟩
    by_cases h6 : i ≤ 112
    · obtain ⟨L,hL,hL',hchk⟩ := chunk6 i (by have := hi.1; omega) h6
      exact ⟨L,hL,by omega,hchk⟩
    have h7 : i ≤ 128 := by omega
    obtain ⟨L,hL,hL',hchk⟩ := chunk7 i (by have := hi.1; omega) h7
    exact ⟨L,hL,by omega,hchk⟩
  obtain ⟨L,hL,hL',hchk⟩ := hcheck
  exact exclude_branch hs hg hp hb hi.1 hL (by omega) hfirst hchk hi.2

end OMA.CoinWindow489584

namespace OMA.CoinWindow489584

/-- Scores and permitted differences for a local window with one older boundary candidate. -/
private def score (h c u j : ℕ) := if j=0 then h+weight (c+(u-1)) else weight (u-j)

private def localLegal (n : ℕ) (js : List ℕ) := js.all fun j => decide (j=0 ∨ weight (n-j)  ≠  1)

private def localBest (h c n : ℕ) (js : List ℕ) := js.any fun j =>
  js.all fun l => decide (l=j ∨ score h c n j  <  score h c n l)

private def localExtension (h c : ℕ) : ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => true
  | d+1, n, js =>
      (localLegal n js && localExtension h c d (n+1) (n::js)) ||
      (localBest h c n js && localExtension h c d (n+1) js)

private theorem local_reflection (h c : ℕ) (T : ℕ → Prop) (n d : ℕ) (js : List ℕ)
    (hj : ∀ j, j ∈ js ↔ j < n ∧ T j)
    (hspace : ∀ i j, i < j → j < n+d → T i → T j → i=0 ∨ weight (j-i)  ≠  1)
    (hopt : ∀ u, n ≤ u → u < n+d → ∃! j, j ≤ u ∧ T j ∧
      ∀ l, l ≤ u → T l → score h c u j ≤ score h c u l) :
    localExtension h c d n js = true := by
  induction d generalizing n js with
  | zero => rfl
  | succ d ih =>
    classical
    rw [localExtension,Bool.or_eq_true]
    by_cases hn : T n
    · left
      rw [Bool.and_eq_true]
      constructor
      · apply List.all_eq_true.mpr
        intro j h
        exact decide_eq_true (hspace j n ((hj j).mp h).1 (by omega) ((hj j).mp h).2 hn)
      · apply ih (n+1) (n::js)
        · intro j; simp only [List.mem_cons,hj]; constructor
          · rintro (rfl|h)
            · exact ⟨by omega,hn⟩
            · exact ⟨by omega,h.2⟩
          · rintro ⟨h,hj'⟩
            by_cases h' : j=n
            · exact Or.inl h'
            · exact Or.inr ⟨by omega,hj'⟩
        · simpa only [show n+1+d=n+(d+1) by omega] using hspace
        · intro u hlow hhigh; exact hopt u (by omega) (by omega)
    · right
      rw [Bool.and_eq_true]
      constructor
      · obtain ⟨j,⟨hjn,htj,hjmin⟩,hu⟩ := hopt n le_rfl (by omega)
        apply List.any_eq_true.mpr
        have hjlt : j < n := by by_contra! h; exact hn ((by omega : j=n) ▸ htj)
        refine ⟨j,(hj j).mpr ⟨hjlt,htj⟩,List.all_eq_true.mpr ?_⟩
        intro l hl
        obtain ⟨hln,hlt⟩ := (hj l).mp hl
        apply decide_eq_true
        by_cases hlj : l=j
        · exact Or.inl hlj
        right
        have hle := hjmin l hln.le hlt
        apply lt_of_le_of_ne hle
        intro eq
        exact hlj (hu l ⟨hln.le,hlt,fun m hm htm => eq ▸ hjmin m hm htm⟩)
      · apply ih (n+1) js
        · intro j; rw [hj]; constructor
          · rintro ⟨h,h'⟩; exact ⟨by omega,h'⟩
          · rintro ⟨h,h'⟩; exact ⟨by by_contra! hle; exact hn ((by omega : j=n) ▸ h'),h'⟩
        · simpa only [show n+1+d=n+(d+1) by omega] using hspace
        · intro u hlow hhigh; exact hopt u (by omega) (by omega)

end OMA.CoinWindow489584

namespace OMA.CoinWindow489584
open OMA.S_mo_489584

private theorem weight_blocks (p e v : ℕ) (hv : v < 2^e) : weight (p*2^e+v)=weight p+weight v := by
  induction e generalizing v with
  | zero =>
    have h : v=0 := by simpa using hv
    subst v; simp
  | succ e ih =>
    rw [pow_succ] at hv
    rcases Nat.even_or_odd v with ⟨m,hm⟩|⟨m,hm⟩
    · rw [show v=2*m by omega, show p*2^(e+1)+2*m=2*(p*2^e+m) by ring]
      simpa using ih m (by omega)
    · rw [hm,show p*2^(e+1)+(2*m+1)=2*(p*2^e+m)+1 by ring]; simp; rw [ih m (by omega)]; omega

private def physical (r j : ℕ) := if j=0 then 0 else r+(j-1)

private theorem physical_inj (r : ℕ) (hr : 0 < r) : Function.Injective (physical r) := by
  intro j k h
  simp only [physical] at h
  split_ifs at h  <;> omega

private theorem translate_branch {S : Set ℕ} {k p e c L : ℕ} (hs : UniqueSSR S)
    (hg : ∀ D : ℕ, ∃ a  ∈  S, ∀ c  ∈  S, a < c → a+D < c)
    (hp : ∀ i  ≤  k, 2^i  ∈  S) (hb : ∀ a ∈ S, a < 2^k → ∃ i, a=2^i)
    (r : ℕ) (hr : 0 < r) (hform : r=p*2^e+c) (hsmall : c+L < 2^e)
    (hL : r+L < 2^k) (hfirst : ∀ l, 0 < l → l < r → 2^k+l ∉ S)
    (hcheck : localExtension (weight p) c L 2 [1,0]=false) : 2^k+r ∉ S := by
  intro hcoin
  let T (j : ℕ) := 2^k+physical r j ∈ S
  have hzero : 2^k+0 ∈ S := by simpa using hp k le_rfl
  have hstart : ∀ j, j ∈ ([1,0]:List ℕ) ↔ j < 2 ∧ T j := by
    intro j
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · rintro (rfl|rfl)
      · exact ⟨by decide,by simpa [T,physical] using hcoin⟩
      · exact ⟨by decide,by simpa [T,physical] using hzero⟩
    · rintro ⟨hj,_⟩; omega
  have hspace : ∀ i j, i < j → j < 2+L → T i → T j → i=0 ∨ weight (j-i)  ≠  1 := by
    intro i j hij hj hti htj
    by_cases hi : i=0
    · exact Or.inl hi
    · have hj0 : j ≠ 0 := by omega
      change 2^k+physical r i ∈ S at hti
      change 2^k+physical r j ∈ S at htj
      simp only [physical,hi,hj0,if_false] at hti htj
      have hs' := spacing hs hg hp (i:=r+(i-1)) (j:=r+(j-1)) (by omega) (by omega) hti htj
      exact Or.inr (by simpa only [show r+(j-1)-(r+(i-1))=j-i by omega] using hs')
  have hn := local_reflection (weight p) c T 2 L [1,0] hstart hspace (fun n hn htop => by
    let u := r+(n-1)
    have hu : u < 2^k := by dsimp [u]; omega
    have scores (j : ℕ) : score (weight p) c n j=weight (u-physical r j) := by
      by_cases hz : j=0
      · rw [hz]; simp only [score,physical,ite_true,Nat.sub_zero]
        rw [show u=p*2^e+(c+(n-1)) by dsimp [u]; omega,weight_blocks _ _ _ (by omega)]
      · simp only [score,physical,if_neg hz]
        congr 1; dsimp [u]; omega
    have forward (j : ℕ) (hj : j ≤ n) : physical r j  ≤  u := by
      dsimp [u,physical]; split_ifs  <;> omega
    have inverse (l : ℕ) (hl : l ≤ u) (hcl : 2^k+l ∈ S) :
        ∃ j, j ≤ n ∧ T j ∧ physical r j=l := by
      by_cases hz : l=0
      · subst l; exact ⟨0,by omega,hzero,rfl⟩
      have hrl : r ≤ l := by by_contra! h; exact hfirst l (by omega) h hcl
      have hmap : physical r (l-r+1)=l := by simp [physical]; omega
      exact ⟨l-r+1,by dsimp [u] at hl; omega,by simpa only [T,hmap] using hcl,hmap⟩
    obtain ⟨l,⟨hl,hcl,hmin⟩,huniq⟩ := nearest_unique hs hp hb u hu
    obtain ⟨j,hj,htj,hjmap⟩ := inverse l hl hcl
    refine ⟨j,⟨hj,htj,?_⟩,?_⟩
    · intro b hbn htb
      rw [scores,scores,hjmap]
      exact hmin _ (forward b hbn) htb
    · rintro b ⟨hbn,htb,hbmin⟩
      apply physical_inj r hr
      rw [hjmap]
      apply huniq _ ⟨forward b hbn,htb,?_⟩
      intro m hm hcm
      obtain ⟨z,hzn,htz,hzmap⟩ := inverse m hm hcm
      have h := hbmin z hzn htz
      rwa [scores,scores,hzmap] at h)
  rw [hcheck] at hn
  contradiction

end OMA.CoinWindow489584

namespace OMA.CoinWindow489584
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 30000 in

private theorem local_1_1 (c : ℕ) (lo : 1 ≤ c) (hi : c ≤ 8) :
    ∃ L : ℕ, L < 300 ∧ localExtension 1 c L 2 [1,0]=false := by
  interval_cases c
  · exact ⟨4, by decide, by decide +kernel⟩
  · exact ⟨16, by decide, by decide +kernel⟩
  · exact ⟨16, by decide, by decide +kernel⟩
  · exact ⟨36, by decide, by decide +kernel⟩
  · exact ⟨4, by decide, by decide +kernel⟩
  · exact ⟨36, by decide, by decide +kernel⟩
  · exact ⟨16, by decide, by decide +kernel⟩
  · exact ⟨72, by decide, by decide +kernel⟩

end OMA.CoinWindow489584

namespace OMA.CoinWindow489584
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 30000 in

private theorem local_1_9 (c : ℕ) (lo : 9 ≤ c) (hi : c ≤ 16) :
    ∃ L : ℕ, L < 300 ∧ localExtension 1 c L 2 [1,0]=false := by
  interval_cases c
  · exact ⟨24, by decide, by decide +kernel⟩
  · exact ⟨16, by decide, by decide +kernel⟩
  · exact ⟨16, by decide, by decide +kernel⟩
  · exact ⟨72, by decide, by decide +kernel⟩
  · exact ⟨4, by decide, by decide +kernel⟩
  · exact ⟨36, by decide, by decide +kernel⟩
  · exact ⟨29, by decide, by decide +kernel⟩
  · exact ⟨147, by decide, by decide +kernel⟩

end OMA.CoinWindow489584

namespace OMA.CoinWindow489584
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 30000 in

private theorem local_1_17 (c : ℕ) (lo : 17 ≤ c) (hi : c ≤ 24) :
    ∃ L : ℕ, L < 300 ∧ localExtension 1 c L 2 [1,0]=false := by
  interval_cases c
  · exact ⟨16, by decide, by decide +kernel⟩
  · exact ⟨52, by decide, by decide +kernel⟩
  · exact ⟨29, by decide, by decide +kernel⟩
  · exact ⟨36, by decide, by decide +kernel⟩
  · exact ⟨36, by decide, by decide +kernel⟩
  · exact ⟨36, by decide, by decide +kernel⟩
  · exact ⟨16, by decide, by decide +kernel⟩
  · exact ⟨147, by decide, by decide +kernel⟩

end OMA.CoinWindow489584

namespace OMA.CoinWindow489584
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 30000 in

private theorem local_1_25 (c : ℕ) (lo : 25 ≤ c) (hi : c ≤ 32) :
    ∃ L : ℕ, L < 300 ∧ localExtension 1 c L 2 [1,0]=false := by
  interval_cases c
  · exact ⟨36, by decide, by decide +kernel⟩
  · exact ⟨16, by decide, by decide +kernel⟩
  · exact ⟨16, by decide, by decide +kernel⟩
  · exact ⟨72, by decide, by decide +kernel⟩
  · exact ⟨4, by decide, by decide +kernel⟩
  · exact ⟨62, by decide, by decide +kernel⟩
  · exact ⟨49, by decide, by decide +kernel⟩
  · exact ⟨299, by decide, by decide +kernel⟩

end OMA.CoinWindow489584

namespace OMA.CoinWindow489584
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 30000 in

private theorem local_2_1 (c : ℕ) (lo : 1 ≤ c) (hi : c ≤ 8) :
    ∃ L : ℕ, L < 300 ∧ localExtension 2 c L 2 [1,0]=false := by
  interval_cases c
  · exact ⟨16, by decide, by decide +kernel⟩
  · exact ⟨36, by decide, by decide +kernel⟩
  · exact ⟨36, by decide, by decide +kernel⟩
  · exact ⟨72, by decide, by decide +kernel⟩
  · exact ⟨36, by decide, by decide +kernel⟩
  · exact ⟨72, by decide, by decide +kernel⟩
  · exact ⟨72, by decide, by decide +kernel⟩
  · exact ⟨147, by decide, by decide +kernel⟩

end OMA.CoinWindow489584

namespace OMA.CoinWindow489584
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 30000 in

private theorem local_2_9 (c : ℕ) (lo : 9 ≤ c) (hi : c ≤ 16) :
    ∃ L : ℕ, L < 300 ∧ localExtension 2 c L 2 [1,0]=false := by
  interval_cases c
  · exact ⟨16, by decide, by decide +kernel⟩
  · exact ⟨72, by decide, by decide +kernel⟩
  · exact ⟨72, by decide, by decide +kernel⟩
  · exact ⟨147, by decide, by decide +kernel⟩
  · exact ⟨36, by decide, by decide +kernel⟩
  · exact ⟨147, by decide, by decide +kernel⟩
  · exact ⟨147, by decide, by decide +kernel⟩
  · exact ⟨299, by decide, by decide +kernel⟩

end OMA.CoinWindow489584

namespace OMA.CoinWindow489584
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 30000 in

private theorem local_3_1 (c : ℕ) (lo : 1 ≤ c) (hi : c ≤ 8) :
    ∃ L : ℕ, L < 300 ∧ localExtension 3 c L 2 [1,0]=false := by
  interval_cases c
  · exact ⟨36, by decide, by decide +kernel⟩
  · exact ⟨72, by decide, by decide +kernel⟩
  · exact ⟨72, by decide, by decide +kernel⟩
  · exact ⟨147, by decide, by decide +kernel⟩
  · exact ⟨72, by decide, by decide +kernel⟩
  · exact ⟨147, by decide, by decide +kernel⟩
  · exact ⟨147, by decide, by decide +kernel⟩
  · exact ⟨299, by decide, by decide +kernel⟩

end OMA.CoinWindow489584

namespace OMA.CoinWindow489584
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 30000 in

private theorem local_3_9 (c : ℕ) (lo : 9 ≤ c) (hi : c ≤ 15) :
    ∃ L : ℕ, L < 300 ∧ localExtension 3 c L 2 [1,0]=false := by
  interval_cases c
  · exact ⟨72, by decide, by decide +kernel⟩
  · exact ⟨147, by decide, by decide +kernel⟩
  · exact ⟨147, by decide, by decide +kernel⟩
  · exact ⟨299, by decide, by decide +kernel⟩
  · exact ⟨147, by decide, by decide +kernel⟩
  · exact ⟨299, by decide, by decide +kernel⟩
  · exact ⟨299, by decide, by decide +kernel⟩

end OMA.CoinWindow489584

namespace OMA.CoinWindow489584
open OMA.S_mo_489584

private theorem separated_blocks {S : Set ℕ} {k p e c r : ℕ} (hs : UniqueSSR S)
    (hg : ∀ D : ℕ, ∃ a ∈ S, ∀ b ∈ S, a<b → a+D<b)
    (hp : ∀ i ≤ k, 2^i ∈ S) (hb : ∀ a∈S, a<2^k → ∃ i, a=2^i)
    (hr : 0 < r) (hform : r=p*2^e+c) (hc : 0 < c)
    (hk : c+299 < 2^e) (hB : r+299 < 2^k)
    (hfirst : ∀ l, 0 < l → l<r → 2^k+l∉S)
    (hbits : weight p=1 ∧ c≤32 ∨ weight p=2 ∧ c≤16 ∨ weight p=3 ∧ c≤15) :
    2^k+r∉S := by
  have hcheck : ∃ L : ℕ, L<300 ∧ localExtension (weight p) c L 2 [1,0]=false := by
    rcases hbits with ⟨w,h⟩|⟨w,h⟩|⟨w,h⟩
    · rw [w]
      by_cases h1 : c ≤ 8
      · exact local_1_1 c (by omega) h1
      by_cases h9 : c ≤ 16
      · exact local_1_9 c (by omega) h9
      by_cases h17 : c ≤ 24
      · exact local_1_17 c (by omega) h17
      exact local_1_25 c (by omega) h
    · rw [w]
      by_cases h1 : c ≤ 8
      · exact local_2_1 c (by omega) h1
      exact local_2_9 c (by omega) h
    · rw [w]
      by_cases h1 : c ≤ 8
      · exact local_3_1 c (by omega) h1
      exact local_3_9 c (by omega) h
  obtain ⟨L,hL,hcheck⟩ := hcheck
  exact translate_branch hs hg hp hb r hr hform (by omega) (by omega) hfirst hcheck

end OMA.CoinWindow489584

namespace OMA.CoinWindow489584
open OMA.S_mo_489584

/-- Conditions remaining after the uniform certificates near the initial power
and after a separated group of high binary digits have been applied. -/
private def Unexcluded (k r : ℕ) : Prop :=
  (∀ i < k, ∀ j ≤ k, r + 2^i ≠ 2^j) ∧ (300 ≤ 2^k → 128 < r) ∧
    ∀ p ≤ r, ∀ e ≤ r, ∀ c ≤ r, r=p*2^e+c → 0 < c → c+299 < 2^e → r+299 < 2^k →
      ¬ (weight p=1 ∧ c ≤ 32 ∨ weight p=2 ∧ c ≤ 16 ∨ weight p=3 ∧ c ≤ 15)

private theorem surviving_offsets {k r : ℕ} (hr : 0 < r) (_hr' : r < 2^k)
    (h : ¬ FinitelyExcluded k r) : Unexcluded k r := by
  have hall (m : ℕ) : survives k r m=true := by
    cases hm : survives k r m with
    | true => rfl
    | false => exact False.elim (h ⟨m,hm⟩)
  obtain ⟨f,hf⟩ := (compactness k r).mp hall
  have good (n : ℕ) := ((checked_expand k r n f).mp (hf n)).1.1
  have two : 1 < 2^k+r := by have := Nat.two_pow_pos k; omega
  have agree (j : ℕ) (hj : j < 2^k+r) : f j=true ↔ weight j=1 :=
    ((checked_expand k r j f).mp (hf j)).1.2 j le_rfl hj
  have fone := (agree 1 two).mpr (by decide)
  obtain ⟨_,_,gap,uni⟩ := (good_iff fone).mp good
  let S := {x | f x=true}
  have first : 2^k+r ∈ S := ((checked_expand k r (2^k+r) f).mp (hf _)).2 le_rfl
  have powMem (i : ℕ) (hi : i ≤ k) : 2^i∈S := by
    have := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hi
    exact (agree (2^i) (by omega)).mpr ((weight_one_iff _).mpr ⟨i,rfl⟩)
  have below (a : ℕ) (ha : a∈S) (hb : a < 2^k) : ∃ i, a=2^i :=
    (weight_one_iff _).mp ((agree a (by omega)).mp ha)
  refine ⟨?_,?_,?_⟩
  · intro i hik j hj heq
    have ha : 2^j ≤ 2^k := Nat.pow_le_pow_right (by decide) hj
    have hd : 2*(2^i) ≤ 2^k := by
      simpa only [pow_succ,mul_comm] using Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hik
    have htwo : 2*(2^i)∈S := by simpa only [pow_succ,mul_comm] using powMem (i+1) hik
    have hforced : (2^k+r)+2^i∈S :=
      pair_forces uni first (powMem i hik.le) (powMem k le_rfl) (powMem j hj)
        (by omega) (by omega) (by omega) (by omega)
    exact no_doubled_step uni gap (by positivity : 0<(2:ℕ)^i) (powMem i hik.le) htwo
      (by omega) first hforced
  · intro hB
    by_contra! hsmall
    exact initial_window hB uni gap powMem below r hr hsmall first
  · intro p _ e _ c _ heq hc hce hB hbits
    apply separated_blocks uni gap powMem below hr heq hc hce hB _ hbits first
    intro j hj hjr hmem
    have hbit := (agree (2^k+j) (by omega)).mp hmem
    exact power_gap hj (by omega) hbit

end OMA.CoinWindow489584

namespace OMA.R_mo_489584_R2
open OMA.CoinWindow489584

/-- A finite obstruction for each first insertion in the lower half of the
gap between successive powers of two. -/
def H1 : Prop :=
  let weight (n : ℕ) := n.bitIndices.length
  let mask (f : ℕ → Bool) (m : ℕ) := (Finset.range (m+1)).filter (fun x => f x)
  let reps (A : Finset ℕ) (n : ℕ) : Finset (Multiset ℕ) :=
    ((Finset.range (n+1)).biUnion fun k => (A.sym k).image (fun m => m.1)).filter (fun m => m.sum=n)
  let uniqueTest (A : Finset ℕ) (n : ℕ) : Bool :=
    let R := reps A n
    decide (∃ M ∈ R, ∀ T ∈ R, M.card < T.card ∨ M=T)
  let goodTest (A : Finset ℕ) (n : ℕ) : Bool :=
    decide (0 ∉ A) && decide (A.card^2-A.card ≤ 4*n) &&
    decide (∀ a ∈ A, 2*a ≤ n → ∃ b ∈ A, a < b ∧ b ≤ 2*a) &&
    (decide (n=0) || uniqueTest A n)
  let checked (k r n : ℕ) (f : ℕ → Bool) : Bool :=
    let A := mask f n
    goodTest A n && decide (∀ j : Fin (n+1), (j : ℕ) < 2^k+r → ((j : ℕ) ∈ A ↔ weight j=1)) &&
      decide (2^k+r ≤ n → 2^k+r ∈ A)
  let extendBits {m : ℕ} (b : Fin (m+1) → Bool) (i : ℕ) :=
    if h : i < m+1 then b ⟨i,h⟩ else false
  let survives (k r m : ℕ) : Bool :=
    decide (∃ b : Fin (m+1) → Bool, ∀ n : Fin (m+1), checked k r n (extendBits b)=true)
  let Unexcluded (k r : ℕ) : Prop :=
    (∀ i < k, ∀ j ≤ k, r + 2^i ≠ 2^j) ∧ (300 ≤ 2^k → 128 < r) ∧
      ∀ p ≤ r, ∀ e ≤ r, ∀ c ≤ r, r=p*2^e+c → 0 < c → c+299 < 2^e → r+299 < 2^k →
        ¬ (weight p=1 ∧ c ≤ 32 ∨ weight p=2 ∧ c ≤ 16 ∨ weight p=3 ∧ c ≤ 15)
  ∀ k r : ℕ, 0 < r → 2*r ≤ 2^k → Unexcluded k r →
    ∃ m : ℕ, survives k r m=false

/-- The corresponding finite obstruction for first insertions nearer the upper
power of two. -/
def H2 : Prop :=
  let weight (n : ℕ) := n.bitIndices.length
  let mask (f : ℕ → Bool) (m : ℕ) := (Finset.range (m+1)).filter (fun x => f x)
  let reps (A : Finset ℕ) (n : ℕ) : Finset (Multiset ℕ) :=
    ((Finset.range (n+1)).biUnion fun k => (A.sym k).image (fun m => m.1)).filter (fun m => m.sum=n)
  let uniqueTest (A : Finset ℕ) (n : ℕ) : Bool :=
    let R := reps A n
    decide (∃ M ∈ R, ∀ T ∈ R, M.card < T.card ∨ M=T)
  let goodTest (A : Finset ℕ) (n : ℕ) : Bool :=
    decide (0 ∉ A) && decide (A.card^2-A.card ≤ 4*n) &&
    decide (∀ a ∈ A, 2*a ≤ n → ∃ b ∈ A, a < b ∧ b ≤ 2*a) &&
    (decide (n=0) || uniqueTest A n)
  let checked (k r n : ℕ) (f : ℕ → Bool) : Bool :=
    let A := mask f n
    goodTest A n && decide (∀ j : Fin (n+1), (j : ℕ) < 2^k+r → ((j : ℕ) ∈ A ↔ weight j=1)) &&
      decide (2^k+r ≤ n → 2^k+r ∈ A)
  let extendBits {m : ℕ} (b : Fin (m+1) → Bool) (i : ℕ) :=
    if h : i < m+1 then b ⟨i,h⟩ else false
  let survives (k r m : ℕ) : Bool :=
    decide (∃ b : Fin (m+1) → Bool, ∀ n : Fin (m+1), checked k r n (extendBits b)=true)
  let Unexcluded (k r : ℕ) : Prop :=
    (∀ i < k, ∀ j ≤ k, r + 2^i ≠ 2^j) ∧ (300 ≤ 2^k → 128 < r) ∧
      ∀ p ≤ r, ∀ e ≤ r, ∀ c ≤ r, r=p*2^e+c → 0 < c → c+299 < 2^e → r+299 < 2^k →
        ¬ (weight p=1 ∧ c ≤ 32 ∨ weight p=2 ∧ c ≤ 16 ∨ weight p=3 ∧ c ≤ 15)
  ∀ k r : ℕ, r < 2^k → 2^k < 2*r → Unexcluded k r →
    ∃ m : ℕ, survives k r m=false

theorem main : H1 → H2 → type_of% @OMA.S_mo_489584.main := by
  intro lower upper
  change (∀ k r : ℕ, 0 < r → 2*r ≤ 2^k → Unexcluded k r →
    ∃ m : ℕ, survives k r m=false) at lower
  change (∀ k r : ℕ, r < 2^k → 2^k < 2*r → Unexcluded k r →
    ∃ m : ℕ, survives k r m=false) at upper
  apply finite_criterion.mpr
  intro k r hr hr'
  by_contra h
  have hU := surviving_offsets hr hr' h
  rcases le_or_gt (2*r) (2^k) with half|half
  · exact h (lower k r hr half hU)
  · exact h (upper k r hr' half hU)

end OMA.R_mo_489584_R2
