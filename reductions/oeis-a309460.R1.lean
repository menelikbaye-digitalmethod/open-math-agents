import OMAStatements.S_oeis_a309460

/-!
# Cofinite coverage of the divisor-concatenation counts

For positive m let N(m) count ordered pairs of its divisors whose decimal
concatenation is prime. Every attained count has infinitely many witnesses.
There is one positive master integer w such that for every positive multiple m
of w, adjoining a suitably chosen arbitrarily large prime factor increases N(m)
by exactly one. Thus every n at least N(w) is attained infinitely often.

The analytic input H1 is the fixed-form dyadic corollary of James Maynard's
Theorem 3.4 in "Dense clusters of primes in subsets", Compositio Math. 152
(2016), https://arxiv.org/abs/1405.2593. Choose m=2, fixed epsilon=1/100
and y=x there. H2 asks for one witness per count in a finite interval.

The tuple is L_i(t)=10^i(t+1)-1. Nonproportional unwanted concatenations are
blocked by separate primes and CRT while preserving admissibility. Both
decimal-length offsets on the chosen decade are blocked. Only pairs of the
form (L_i,10^h-1), giving L_(i+h), can contribute. Taking the last prime
tuple index preserves the count. Taking the penultimate increases it by one
provided the necessary all-nines suffixes divide m.

The elementary unit-multiplier proof was supplied by Goedel-Prover-V2-8B.
Source problem: https://oeis.org/A309460.
-/


namespace OMA.R_oeis_a309460_R1
open OMA.S_oeis_a309460

private theorem proper_factor {a n : ℕ} (hl : 1 < a) (hu : a < n) (hd : a ∣ n) :
    ¬ n.Prime := by
  intro hp
  rcases (Nat.dvd_prime hp).mp hd with hh|hh <;> omega

private theorem div_split {m p d : ℕ} (hm : 0 < m) (hp : p.Prime) :
    d ∈ (m*p).divisors ↔ d ∈ m.divisors ∨ ∃ u ∈ m.divisors, d=p*u := by
  constructor
  · intro hd
    have he := Nat.dvd_of_mem_divisors hd
    by_cases h : p ∣ d
    · obtain ⟨u,rfl⟩ := h
      rw [mul_comm m p] at he
      exact Or.inr ⟨u,Nat.mem_divisors.mpr ⟨(Nat.mul_dvd_mul_iff_left hp.pos).mp he,hm.ne'⟩,rfl⟩
    · exact Or.inl (Nat.mem_divisors.mpr
        ⟨(hp.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_right he,hm.ne'⟩)
  · rintro (hd | ⟨u,hu,rfl⟩)
    · exact Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hd).trans (dvd_mul_right ..),(Nat.mul_pos hm hp.pos).ne'⟩
    · rw [mul_comm m p]
      exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left p (Nat.dvd_of_mem_divisors hu),(Nat.mul_pos hp.pos hm).ne'⟩

private theorem two_new_composite {m p u v : ℕ} (hp : p.Prime)
    (hu : u ∈ m.divisors) (hv : v ∈ m.divisors) :
    ¬ (concat (p*u) (p*v)).Prime := by
  have he : concat (p*u) (p*v) = p*(u*10^(Nat.digits 10 (p*v)).length+v) := by
    unfold concat
    ring
  rw [he]
  have h1 := Nat.pos_of_mem_divisors hu
  have h2 := Nat.pos_of_mem_divisors hv
  have h3 : 0 < u*10^(Nat.digits 10 (p*v)).length := by positivity
  exact Nat.not_prime_mul hp.ne_one (by omega)

/-- When precisely the suffixes in S after the single new prefix p give
primes, adjoining p adds exactly card S to the count. -/
theorem count_extension {m p : ℕ} (hm : 0 < m) (hp : p.Prime) (hmp : m < p)
    (S : Finset ℕ) (hS : S ⊆ m.divisors)
    (hleft : ∀ u ∈ m.divisors, ∀ v ∈ m.divisors,
      (concat (p*u) v).Prime ↔ u=1 ∧ v ∈ S)
    (hright : ∀ u ∈ m.divisors, ∀ v ∈ m.divisors,
      ¬ (concat u (p*v)).Prime) :
    count (m*p) = count m + S.card := by
  classical
  let old := (m.divisors ×ˢ m.divisors).filter (fun z : ℕ×ℕ => (concat z.1 z.2).Prime)
  let extra := S.image (fun v => (p,v))
  have hnew : ((m*p).divisors ×ˢ (m*p).divisors).filter
      (fun z : ℕ×ℕ => (concat z.1 z.2).Prime) = old ∪ extra := by
    ext ⟨a,b⟩
    simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_union,old,extra,Finset.mem_image]
    constructor
    · rintro ⟨⟨ha,hb⟩,he⟩
      rcases (div_split hm hp).mp ha with ha | ⟨u,hu,rfl⟩
      · rcases (div_split hm hp).mp hb with hb | ⟨v,hv,rfl⟩
        · exact Or.inl ⟨⟨ha,hb⟩,he⟩
        · exact (hright a ha v hv he).elim
      · rcases (div_split hm hp).mp hb with hb | ⟨v,hv,rfl⟩
        · obtain ⟨rfl,hs⟩ := (hleft u hu b hb).mp he
          exact Or.inr ⟨b,hs,by simp⟩
        · exact (two_new_composite hp hu hv he).elim
    · rintro (⟨⟨ha,hb⟩,he⟩ | ⟨v,hv,he⟩)
      · exact ⟨⟨(div_split hm hp).mpr (Or.inl ha),(div_split hm hp).mpr (Or.inl hb)⟩,he⟩
      · cases he
        have h1 : 1 ∈ m.divisors := Nat.one_mem_divisors.mpr hm.ne'
        refine ⟨⟨(div_split hm hp).mpr (Or.inr ⟨1,h1,by simp⟩),
                   (div_split hm hp).mpr (Or.inl (hS hv))⟩,?_⟩
        simpa using (hleft 1 h1 _ (hS hv)).mpr ⟨rfl,hv⟩
  have hdis : Disjoint old extra := by
    rw [Finset.disjoint_left]
    intro z ho hx
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hx
    have hpd : p ∈ m.divisors := (Finset.mem_product.mp (Finset.mem_filter.mp ho).1).1
    exact (not_le_of_gt hmp) (Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors hpd))
  unfold count
  rw [hnew,Finset.card_union_of_disjoint hdis]
  have he : extra.card = S.card := Finset.card_image_of_injective _ (fun x y h => congrArg Prod.snd h)
  rw [he]

end OMA.R_oeis_a309460_R1

namespace OMA.R_oeis_a309460_R1
open OMA.S_oeis_a309460

/-- Fixed-form specialization of Maynard's Theorem 3.4 on dyadic intervals. -/
def H1 : Prop := ∃ k : ℕ, 2 ≤ k ∧ ∀ F : Fin k → ℕ × ℕ,
    (∀ i, 0 < (F i).1) →
    (∀ i j, i ≠ j → (F i).1 * (F j).2 ≠ (F j).1 * (F i).2) →
    (∀ q : ℕ, q.Prime → ∃ r : ℕ, ∀ i, ¬ q ∣ (F i).1*r+(F i).2) →
    ∃ B : ℕ, ∀ X : ℕ, B ≤ X → ∃ s : ℕ, X ≤ s ∧ s ≤ 2*X ∧
      ∃ i j : Fin k, i < j ∧ ((F i).1*s+(F i).2).Prime ∧ ((F j).1*s+(F j).2).Prime

/-- The finite initial cases for the least tuple size in the analytic theorem. -/
def H2 : Prop :=
  let k₀ := sInf {k : ℕ | 2 ≤ k ∧ ∀ F : Fin k → ℕ × ℕ,
    (∀ i, 0 < (F i).1) →
    (∀ i j, i ≠ j → (F i).1 * (F j).2 ≠ (F j).1 * (F i).2) →
    (∀ q : ℕ, q.Prime → ∃ r : ℕ, ∀ i, ¬ q ∣ (F i).1*r+(F i).2) →
    ∃ B : ℕ, ∀ X : ℕ, B ≤ X → ∃ s : ℕ, X ≤ s ∧ s ≤ 2*X ∧
      ∃ i j : Fin k, i < j ∧ ((F i).1*s+(F i).2).Prime ∧ ((F j).1*s+(F j).2).Prime}
  let w₀ := (Finset.Ico 1 k₀).lcm (fun i => (10:ℕ)^i-1)
  ∀ n : ℕ, 1 ≤ n → n < count w₀ → ∃ m : ℕ, 0 < m ∧ count m = n

end OMA.R_oeis_a309460_R1

namespace OMA.R_oeis_a309460_R1
open OMA.S_oeis_a309460

set_option maxHeartbeats 6000000 in
/-- Every attained count repeats. Above a finite threshold all counts repeat
on multiples of any given positive multiple of w₀, and one can increase the
count by one using a single additional prime factor. -/
theorem cofinite_reduction (hmay : H1) :
  let k₀ := sInf {k : ℕ | 2 ≤ k ∧ ∀ F : Fin k → ℕ × ℕ,
    (∀ i, 0 < (F i).1) →
    (∀ i j, i ≠ j → (F i).1 * (F j).2 ≠ (F j).1 * (F i).2) →
    (∀ q : ℕ, q.Prime → ∃ r : ℕ, ∀ i, ¬ q ∣ (F i).1*r+(F i).2) →
    ∃ B : ℕ, ∀ X : ℕ, B ≤ X → ∃ s : ℕ, X ≤ s ∧ s ≤ 2*X ∧
      ∃ i j : Fin k, i < j ∧ ((F i).1*s+(F i).2).Prime ∧ ((F j).1*s+(F j).2).Prime}
  let w₀ := (Finset.Ico 1 k₀).lcm (fun i => (10:ℕ)^i-1)
  0 < w₀ ∧
  (∀ m : ℕ, 0 < m → ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧ count (m*p)=count m) ∧
  (∀ w : ℕ, 0 < w → w₀ ∣ w → ∀ n : ℕ, count w ≤ n →
      {a : ℕ | 0 < a ∧ w ∣ a ∧ count a=n}.Infinite) ∧
  (∀ m : ℕ, 0 < m → w₀ ∣ m → ∀ B : ℕ,
      ∃ p : ℕ, B < p ∧ p.Prime ∧ count (m*p)=count m+1) := by
  classical



  let ev (f : (ℕ×ℕ)) (t : ℕ) := f.1*t + f.2

  have map_mod {t r M : ℕ} (f : (ℕ×ℕ)) (hr : t ≡ r [MOD M]) :
      ev f t ≡ ev f r [MOD M] := (hr.mul_left f.1).add_right f.2

  let apart (f g : (ℕ×ℕ)) := f.1*g.2 ≠ g.1*f.2

  have separated_root (f : (ℕ×ℕ)) (G : Finset (ℕ×ℕ)) (B : ℕ) (hf : 0 < f.1)
      (hsep : ∀ g ∈ G, apart f g) :
      ∃ q r : ℕ, q.Prime ∧ B < q ∧ 10 < q ∧ q ∣ ev f r ∧ ∀ g ∈ G, ¬ q ∣ ev g r := by
    let d := G.sup (fun g => max (f.1*g.2) (g.1*f.2))
    obtain ⟨q,hq',hq⟩ := Nat.exists_infinite_primes (max (max B 10) (max f.1 d)+1)
    have hB : B < q := by omega
    have h10 : 10 < q := by omega
    have hfq : f.1 < q := by omega
    have hdq : d < q := by omega
    have : Fact q.Prime := ⟨hq⟩
    let r := (-(f.2:ZMod q)/(f.1:ZMod q)).val
    have hn : (f.1:ZMod q) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt hf hfq
    have hz : (ev f r : ZMod q)=0 := by
      dsimp [ev,r]
      push_cast
      rw [ZMod.natCast_zmod_val]
      field_simp
      ring
    refine ⟨q,r,hq,hB,h10,(ZMod.natCast_eq_zero_iff _ _).mp hz,?_⟩
    intro g hg hdiv
    have hzg : (ev g r : ZMod q)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
    have hb : max (f.1*g.2) (g.1*f.2) ≤ d := Finset.le_sup (f:=fun g => max (f.1*g.2) (g.1*f.2)) hg
    have h1 : f.1*g.2 < q := by omega
    have h2 : g.1*f.2 < q := by omega
    have he : (↑(f.1*g.2):ZMod q) = ↑(g.1*f.2) := by
      dsimp [ev] at hz hzg
      push_cast at hz hzg ⊢
      linear_combination f.1 * hzg - g.1 * hz
    have hm := (ZMod.natCast_eq_natCast_iff _ _ _).mp he
    exact hsep g hg (by unfold Nat.ModEq at hm; simpa [Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2] using hm)

  /- A finite family of affine forms can each be forced composite on a
  single progression, while retaining every local admissibility witness
  for a second family at primes outside the newly introduced modulus. -/
  have affine_crt (U G : Finset (ℕ×ℕ))
      (hU : ∀ f ∈ U, 0 < f.1 ∧ ∀ g ∈ G, apart f g) :
      ∃ M t D Q : ℕ, 0<M ∧ t<M ∧ 0<D ∧
        (∀ f ∈ U, ∃ q : ℕ, q.Prime ∧ 10<q ∧ q≤Q ∧ q-1∣D ∧
          ∀ x : ℕ, x ≡ t [MOD M] → q ∣ ev f x) ∧
        (∀ q : ℕ, q.Prime → q∣M → ∀ g ∈ G, ¬ q ∣ ev g t) := by
    classical
    induction U using Finset.induction_on with
    | empty => exact ⟨1,0,1,1,by simp; intro q hq h; exact (hq.ne_one h).elim⟩
    | @insert f U hf ih =>
      obtain ⟨M,t,D,Q,hM,ht,hD,hkill,hsave⟩ :=
        ih (fun g hg => hU g (Finset.mem_insert_of_mem hg))
      obtain ⟨hf₁,hf₂⟩ := hU f (Finset.mem_insert_self ..)
      obtain ⟨q,r,hq,hqM,hq10,hr,hrg⟩ := separated_root f G M hf₁ hf₂
      have hc : M.Coprime q := (hq.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt hM hqM)).symm
      let x := Nat.chineseRemainder hc t r
      have hx : x.val < M*q := Nat.chineseRemainder_lt_mul hc t r hM.ne' hq.ne_zero
      have hxM := x.property.1
      have hxq := x.property.2
      refine ⟨M*q,x.val,D*(q-1),max Q q,Nat.mul_pos hM hq.pos,hx,Nat.mul_pos hD (by omega),?_,?_⟩
      · intro g hg
        rcases Finset.mem_insert.mp hg with rfl | hg
        · refine ⟨q,hq,hq10,le_max_right ..,dvd_mul_left ..,?_⟩
          intro z hz
          exact ((map_mod g ((hz.of_dvd (dvd_mul_left ..)).trans hxq)).dvd_iff dvd_rfl).mpr hr
        · obtain ⟨p,hp,hp10,hpQ,hpD,hgz⟩ := hkill g hg
          refine ⟨p,hp,hp10,hpQ.trans (le_max_left ..),hpD.trans (dvd_mul_right ..),?_⟩
          intro z hz
          exact hgz z ((hz.of_dvd (dvd_mul_right ..)).trans hxM)
      · intro p hp hpd g hg hbad
        rcases hp.dvd_mul.mp hpd with h | h
        · exact hsave p hp h g hg (((map_mod g (hxM.of_dvd h)).dvd_iff dvd_rfl).mp hbad)
        · have he := (Nat.dvd_prime hq).mp h
          have hpp : p=q := he.resolve_left hp.ne_one
          subst p
          exact hrg g hg (((map_mod g hxq).dvd_iff dvd_rfl).mp hbad)


  let scale (i : ℕ) : ℕ := 10^i
  let nines (i : ℕ) : ℕ := scale i - 1
  let chain (i : ℕ) : (ℕ×ℕ) := ⟨scale i,nines i⟩
  let prefixForm (i u v : ℕ) : (ℕ×ℕ) :=
    ⟨u*scale (Nat.digits 10 v).length*scale i,u*scale (Nat.digits 10 v).length*nines i+v⟩
  let suffixForm (i e u v : ℕ) : (ℕ×ℕ) :=
    ⟨v*scale i,u*scale (i+(Nat.digits 10 v).length+e)+v*nines i⟩

  have scale_pos (i : ℕ) : 0 < scale i := by unfold scale; positivity
  have nines_succ (i : ℕ) : nines i + 1 = scale i := by
    have := scale_pos i
    dsimp [nines]
    omega

  have chain_val_add (i t : ℕ) : ev (chain i) t + 1 = scale i*(t+1) := by
    unfold ev chain
    have := nines_succ i
    nlinarith

  let onProg (F : (ℕ×ℕ)) (M r : ℕ) : (ℕ×ℕ) :=
    ⟨F.1*M,F.1*r+F.2⟩

  have val_onProg (F : (ℕ×ℕ)) (M r s : ℕ) :
      ev (onProg F M r) s = ev F (r+M*s) := by
    unfold onProg ev
    ring

  /- Fixed-form, dyadic-interval corollary of Maynard, Dense clusters of primes in
  subsets, Theorem 3.4, with m=2 and fixed epsilon. -/
  let ClusterAt (k : ℕ) : Prop :=
    ∀ F : Fin k → (ℕ×ℕ),
      (∀ i, 0 < (F i).1) →
      (∀ i j, i ≠ j → apart (F i) (F j)) →
      (∀ q : ℕ, q.Prime → ∃ r : ℕ, ∀ i, ¬q ∣ ev (F i) r) →
      ∃ B : ℕ, ∀ X : ℕ, B ≤ X → ∃ s : ℕ, X ≤ s ∧ s ≤ 2*X ∧
        ∃ i j : Fin k, i<j ∧ (ev (F i) s).Prime ∧ (ev (F j) s).Prime

  let MaynardDyadic : Prop := ∃ k : ℕ, 2 ≤ k ∧ ClusterAt k

  have chain_ne {i j : ℕ} (h : i ≠ j) : apart (chain i) (chain j) := by
    change scale i*nines j ≠ scale j*nines i
    intro he
    have h1 := nines_succ i
    have h2 := nines_succ j
    have hs : scale i = scale j := by nlinarith [congrArg (scale i * ·) h2,congrArg (scale j * ·) h1]
    exact h ((Nat.pow_right_injective (by decide : 1<(10:ℕ))) hs)

  have apart_onProg {F G : (ℕ×ℕ)} {M r : ℕ} (hM : 0 < M) (hg : apart F G) :
      apart (onProg F M r) (onProg G M r) := by
    intro he
    dsimp [onProg] at he
    apply hg
    apply Nat.eq_of_mul_eq_mul_left hM
    change F.1*M*(G.1*r+G.2)=G.1*M*(F.1*r+F.2) at he
    nlinarith only [he]

  have chain_admissible {k M t : ℕ} (_hM : 0<M)
      (hs : ∀ q : ℕ, q.Prime → q∣M → ∀ i < k, ¬q ∣ ev (chain i) t) :
      ∀ q : ℕ, q.Prime → ∃ z : ℕ, ∀ i : Fin k, ¬q ∣ ev (onProg (chain i.val) M t) z := by
    intro q hq
    by_cases hd : q ∣ M
    · exact ⟨0,fun i => by simpa [val_onProg] using hs q hq hd i.val i.isLt⟩
    have : Fact q.Prime := ⟨hq⟩
    have hn : (M : ZMod q) ≠ 0 := by simpa [ZMod.natCast_eq_zero_iff] using hd
    let z := ((-1-(t:ZMod q))/(M:ZMod q)).val
    have hz : (↑(t+M*z+1) : ZMod q) = 0 := by
      dsimp [z]
      push_cast
      rw [ZMod.natCast_zmod_val]
      field_simp
      ring
    have hzd : q ∣ t+M*z+1 := (ZMod.natCast_eq_zero_iff _ _).mp hz
    refine ⟨z,?_⟩
    intro i hi
    rw [val_onProg] at hi
    have hd1 : q ∣ ev (chain i.val) (t+M*z)+1 := by
      rw [chain_val_add]
      exact dvd_mul_of_dvd_right hzd _
    exact hq.not_dvd_one ((Nat.dvd_add_right hi).mp hd1)

  have chain_pair_supply {k M t : ℕ} (hM : 0<M)
      (hMay : ClusterAt k)
      (hs : ∀ q : ℕ, q.Prime → q∣M → ∀ i < k, ¬q ∣ ev (chain i) t) :
      ∃ B : ℕ, ∀ X : ℕ, B ≤ X → ∃ s : ℕ, X ≤ s ∧ s ≤ 2*X ∧
        ∃ i j : Fin k, i<j ∧ (ev (chain i.val) (t+M*s)).Prime ∧
          (ev (chain j.val) (t+M*s)).Prime := by
    have h := hMay (fun i => onProg (chain i.val) M t) (fun i => Nat.mul_pos (scale_pos _) hM)
      (fun i j h => apart_onProg hM (chain_ne (fun he => h (Fin.ext he)))) (chain_admissible hM hs)
    simpa only [val_onProg] using h

  have decade_choice {B M r D : ℕ} (hM : 0<M) (hr : r<M) (hD : 0<D) (Q : ℕ) :
      ∃ L X : ℕ, D∣L ∧ Q < 10^L ∧ B ≤ X ∧
        ∀ s : ℕ, X ≤ s → s ≤ 2*X → 10^L  ≤  r+M*s ∧ r+M*s < 3*10^L := by
    let L := D*(B*M+3*M+Q+1)
    have hLE : B*M+3*M+Q+1  ≤  L := by simpa [L] using Nat.mul_le_mul_right (B*M+3*M+Q+1) (show 1≤D by omega)
    have hp : L < 10^L := Nat.lt_pow_self (by decide : 1<(10:ℕ))
    let X := 10^L/M+1
    have hmod := Nat.mod_add_div (10^L) M
    have hrem := Nat.mod_lt (10^L) hM
    have hb : B  ≤  X := by
      dsimp [X]
      by_contra! h
      have := Nat.mul_le_mul_left M h.le
      nlinarith
    refine ⟨L,X,dvd_mul_right ..,by omega,hb,?_⟩
    intro s h1 h2
    have h₁ := Nat.mul_le_mul_left M h1
    have h₂ := Nat.mul_le_mul_left M h2
    dsimp [X] at h₁ h₂
    have h3M : 3*M < 10^L := by omega
    have hre : 0 ≤ 10^L%M := Nat.zero_le _
    constructor <;> nlinarith


  have scale_add (a b : ℕ) : scale (a+b)=scale a*scale b := pow_add .. 

  have chain_ge (i t : ℕ) : t  ≤  ev (chain i) t := by
    dsimp [ev,chain]
    have h := Nat.mul_le_mul_right t (show 1 ≤ scale i from scale_pos i)
    simp only [one_mul] at h
    omega

  have scale_bounds {L i t : ℕ} (ht : scale L  ≤  t) (ht' : t < 3*scale L) :
      scale (L+i)  ≤  ev (chain i) t ∧ ev (chain i) t < 3*scale (L+i) := by
    have he := chain_val_add i t
    have h1 := Nat.mul_le_mul_right (scale i) ht
    have h2 := Nat.mul_le_mul_right (scale i) (show t+1  ≤  3*scale L by omega)
    rw [scale_add]
    constructor
    · dsimp [ev,chain]
      nlinarith
    · nlinarith

  have digit_offset {L i t v : ℕ} (hv : 0<v) (h1 : scale L  ≤  t) (h2 : t<3*scale L) :
      ∃ e : ℕ, e ≤ 1 ∧ (Nat.digits 10 (ev (chain i) t*v)).length=L+i+(Nat.digits 10 v).length+e := by
    obtain ⟨hl,hu⟩ := scale_bounds (i:=i) h1 h2
    have h₀ : v < scale (Nat.digits 10 v).length := Nat.lt_base_pow_length_digits (by decide)
    have hz : 0 < (Nat.digits 10 v).length :=
      (Nat.lt_digits_length_iff (by decide : 1<10) v).mpr (by simpa using (show 1 ≤ v by omega))
    obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero hz.ne'
    have hvlow : scale d  ≤  v := (Nat.lt_digits_length_iff (by decide : 1<10) v).mp (by omega)
    have hdlo : L+i+d < (Nat.digits 10 (ev (chain i) t*v)).length :=
      (Nat.lt_digits_length_iff (by decide : 1<10) _).mpr (by
        change scale (L+i+d)  ≤  _
        rw [scale_add]
        exact Nat.mul_le_mul hl hvlow)
    have hdhi : (Nat.digits 10 (ev (chain i) t*v)).length  ≤  L+i+(Nat.digits 10 v).length+1 := by
      apply (Nat.digits_length_le_iff (by decide : 1<10) _).mpr
      change _ < scale (L+i+(Nat.digits 10 v).length+1)
      rw [scale_add,scale_add]
      have hmul := Nat.mul_lt_mul_of_pos_right hu hv
      have hmul' := Nat.mul_le_mul_left (3*scale (L+i)) h₀.le
      change _ < scale (L+i)*scale (Nat.digits 10 v).length*10
      nlinarith only [hmul,hmul',Nat.zero_le (scale (L+i)*scale (Nat.digits 10 v).length)]
    refine ⟨(Nat.digits 10 (ev (chain i) t*v)).length-(L+i+(Nat.digits 10 v).length),by omega,by omega⟩

  have prefix_eval (i t u v : ℕ) :
      concat (ev (chain i) t*u) v=ev (prefixForm i u v) t := by
    unfold concat ev chain prefixForm scale
    ring

  have suffix_mod {i e L q t u v : ℕ} (hq : q.Prime) (hq10 : 10<q) (hL : q-1∣L)
      (he : (Nat.digits 10 (ev (chain i) t*v)).length=L+i+(Nat.digits 10 v).length+e) :
      concat u (ev (chain i) t*v) ≡ ev (suffixForm i e u v) t [MOD q] := by
    have hc : Nat.Coprime 10 q := (hq.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide : 0<10) hq10)).symm
    obtain ⟨j,hj⟩ := hL
    have hten : scale L ≡ 1 [MOD q] := by
      unfold scale
      rw [hj,pow_mul,←Nat.totient_prime hq]
      simpa using (Nat.ModEq.pow_totient hc).pow j
    calc concat u (ev (chain i) t*v) =
        u*(scale L*scale (i+(Nat.digits 10 v).length+e))+ev (chain i) t*v := by
          unfold concat
          rw [he]
          change u*scale _+_ = _
          rw [show L+i+(Nat.digits 10 v).length+e=L+(i+(Nat.digits 10 v).length+e) by omega,scale_add]
      _ ≡ u*(1*scale (i+(Nat.digits 10 v).length+e))+ev (chain i) t*v [MOD q] :=
        ((hten.mul_right _).mul_left u).add_right _
      _ = ev (suffixForm i e u v) t := by dsimp [ev,chain,suffixForm]; ring

  have prefix_large {u v t i : ℕ} (hu : 0<u) (hv : 0<v) :
      t < concat (ev (chain i) t*u) v := by
    have ht := chain_ge i t
    have h1 := Nat.mul_le_mul_left (ev (chain i) t) (show 1 ≤ u by omega)
    have h2 := Nat.mul_le_mul_left (ev (chain i) t*u)
      (show 1 ≤ scale (Nat.digits 10 v).length from scale_pos _)
    unfold concat
    change t < _*scale _+v
    simp only [mul_one] at h1 h2
    omega

  have suffix_large {u v t i : ℕ} (hu : 0<u) (hv : 0<v) :
      t < concat u (ev (chain i) t*v) := by
    have ht := chain_ge i t
    have h1 := Nat.mul_le_mul_left (ev (chain i) t) (show 1 ≤ v by omega)
    have h2 : 0 < u*10^(Nat.digits 10 (ev (chain i) t*v)).length := by positivity
    unfold concat
    simp only [mul_one] at h1
    omega


  have nines_len {h : ℕ} (hh : 0 < h) : (Nat.digits 10 (nines h)).length=h := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
    have hs := nines_succ (d+1)
    have he : scale (d+1)=scale d*10 := scale_add d 1
    have hp := scale_pos d
    apply le_antisymm
    · apply (Nat.digits_length_le_iff (by decide : 1 < 10) _).mpr
      change nines (d+1)  <  scale (d+1)
      omega
    · apply (Nat.lt_digits_length_iff (by decide : 1 < 10) _).mpr
      change scale d  ≤  nines (d+1)
      omega

  have concat_chain {i j : ℕ} (h : i < j) (t : ℕ) :
      concat (ev (chain i) t) (nines (j-i)) = ev (chain j) t := by
    unfold concat
    rw [nines_len (by omega)]
    change ev (chain i) t * scale (j-i)+nines (j-i) = ev (chain j) t
    have he : scale j=scale i*scale (j-i) := by
      conv_lhs => rw [show j=i+(j-i) by omega]
      exact scale_add .. 
    have h1 := chain_val_add i t
    have h2 := chain_val_add j t
    have h3 := nines_succ (j-i)
    nlinarith only [congrArg (· * scale (j-i)) h1,h2,h3,congrArg (·*(t+1)) he]

  let pool (k m : ℕ) : Finset (ℕ×ℕ) := (Finset.range k).biUnion fun i =>
    m.divisors.biUnion fun u => m.divisors.biUnion fun v =>
      {prefixForm i u v,suffixForm i 0 u v,suffixForm i 1 u v}

  have pool_member {k m i u v : ℕ} (hi : i < k) (hu : u ∈ m.divisors) (hv : v ∈ m.divisors)
      {F : (ℕ×ℕ)} (h : F=prefixForm i u v ∨ F=suffixForm i 0 u v ∨ F=suffixForm i 1 u v) :
      F ∈ pool k m := by
    unfold pool
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr hi,Finset.mem_biUnion.mpr
      ⟨u,hu,Finset.mem_biUnion.mpr ⟨v,hv,by simpa using h⟩⟩⟩

  have pool_pos {k m : ℕ} {F : (ℕ×ℕ)} (hf : F ∈ pool k m) : 0  <  F.1 := by
    simp only [pool,Finset.mem_biUnion,Finset.mem_range,Finset.mem_insert,Finset.mem_singleton] at hf
    obtain ⟨i,_,u,hu,v,hv,hh⟩ := hf
    have hu' := Nat.pos_of_mem_divisors hu
    have hv' := Nat.pos_of_mem_divisors hv
    rcases hh with rfl|rfl|rfl  <;> dsimp [prefixForm,suffixForm,scale]  <;> positivity

  let PrefixClass : Prop :=
    ∀ {i j u v : ℕ}, 0 < u → 0 < v →
      (prefixForm i u v).1*(chain j).2=(chain j).1*(prefixForm i u v).2 →
      (∃ e : ℕ, 1 < e ∧ (prefixForm i u v).1=e*(chain j).1 ∧
        (prefixForm i u v).2=e*(chain j).2) ∨ (i < j ∧ u=1 ∧ v=nines (j-i))

  let SuffixApart : Prop := ∀ (i j e : ℕ) {u v : ℕ}, 0 < u → apart (suffixForm i e u v) (chain j)

  have filtered_tuple {k m : ℕ} (hm : 0 < m) (hMay : ClusterAt k)
      (hPref : PrefixClass) (hSuf : SuffixApart) (B : ℕ) :
      ∃ t : ℕ, max B m  <  t ∧
        (∃ i j : Fin k, i < j ∧ (ev (chain i.val) t).Prime ∧ (ev (chain j.val) t).Prime) ∧
        (∀ i < k, ∀ u ∈ m.divisors, ∀ v ∈ m.divisors,
          (concat (ev (chain i) t*u) v).Prime ↔ u=1 ∧ ∃ j < k, i < j ∧ v=nines (j-i) ∧ (ev (chain j) t).Prime) ∧
        (∀ i < k, ∀ u ∈ m.divisors, ∀ v ∈ m.divisors, ¬ (concat u (ev (chain i) t*v)).Prime) := by
    classical
    let G := (Finset.range k).image chain
    let U := (pool k m).filter (fun F => ∀ g ∈ G, apart F g)
    obtain ⟨M,r,D,Q,hM,hr,hD,hkill,hsave⟩ := affine_crt U G
      (fun f hf => ⟨pool_pos (Finset.mem_filter.mp hf).1,(Finset.mem_filter.mp hf).2⟩)
    have hG {j : ℕ} (hj : j < k) : chain j ∈ G :=
      Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,rfl⟩
    obtain ⟨B₀,hmany⟩ := chain_pair_supply hM hMay (fun q hq hqd i hi => hsave q hq hqd _ (hG hi))
    obtain ⟨L,X,hDL,hQL,hBX,hinterval⟩ := decade_choice hM hr hD (max Q (max B m))
    obtain ⟨s,hs₁,hs₂,i₀,j₀,hij,hip,hjp⟩ := hmany X hBX
    let t := r+M*s
    obtain ⟨ht₁,ht₂⟩ := hinterval s hs₁ hs₂
    change scale L  ≤  t at ht₁
    change t  <  3*scale L at ht₂
    change max Q (max B m)  <  scale L at hQL
    have htB : max B m  <  t := by omega
    have htQ : Q  <  t := by omega
    have htm : 1 < t := by omega
    have htmod : t ≡ r [MOD M] := by simp [Nat.ModEq,t]
    have block (F : (ℕ×ℕ)) (hp : F ∈ pool k m) (ha : ∀ j < k, apart F (chain j)) :
        ∃ q : ℕ, q.Prime ∧ 10 < q ∧ q < t ∧ q-1 ∣ L ∧ q ∣ ev F t := by
      have hu : F ∈ U := Finset.mem_filter.mpr ⟨hp,by
        intro g hg
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hg
        exact ha j (Finset.mem_range.mp hj)⟩
      obtain ⟨q,hq,hq10,hqq,hqd,hqf⟩ := hkill _ hu
      exact ⟨q,hq,hq10,by omega,hqd.trans hDL,hqf _ htmod⟩
    refine ⟨t,htB,⟨i₀,j₀,hij,hip,hjp⟩,?_,?_⟩
    · intro i hi u hu v hv
      have hupos := Nat.pos_of_mem_divisors hu
      have hvpos := Nat.pos_of_mem_divisors hv
      constructor
      · intro hprime
        by_cases ha : ∀ j < k, apart (prefixForm i u v) (chain j)
        · obtain ⟨q,hq,_,hqt,_,hqd⟩ := block _ (pool_member hi hu hv (Or.inl rfl)) ha
          rw [←prefix_eval] at hqd
          exact (proper_factor hq.one_lt (hqt.trans (prefix_large hupos hvpos)) hqd hprime).elim
        · push Not at ha
          obtain ⟨j,hj,he⟩ := ha
          rcases hPref hupos hvpos (not_ne_iff.mp he) with ⟨e,he₁,he₂,he₃⟩ | ⟨hij,rfl,rfl⟩
          · rw [prefix_eval] at hprime
            have hmul : ev (prefixForm i u v) t=e*ev (chain j) t := by
              dsimp only [ev]
              rw [he₂,he₃]
              ring
            rw [hmul] at hprime
            exact (Nat.not_prime_mul (by omega) (by have := chain_ge j t; omega) hprime).elim
          · refine ⟨rfl,j,hj,hij,rfl,?_⟩
            simpa [concat_chain hij] using hprime
      · rintro ⟨rfl,j,hj,hij,rfl,hp⟩
        simpa [concat_chain hij] using hp
    · intro i hi u hu v hv
      have hup := Nat.pos_of_mem_divisors hu
      have hvp := Nat.pos_of_mem_divisors hv
      obtain ⟨e,he₁,he₂⟩ := digit_offset (i:=i) hvp ht₁ ht₂
      have hF : suffixForm i e u v ∈ pool k m := by
        apply pool_member hi hu hv
        rcases (show e=0 ∨ e=1 by omega) with rfl|rfl  <;> simp
      obtain ⟨q,hq,hq10,hqt,hqL,hqF⟩ := block _ hF (fun j _ => hSuf i j e hup)
      exact proper_factor hq.one_lt (hqt.trans (suffix_large hup hvp)) (((suffix_mod hq hq10 hqL he₂).dvd_iff dvd_rfl).mpr hqF)


  /- This positive integer contains every required decimal suffix. -/
  let seed (k : ℕ) := (Finset.Ico 1 k).lcm nines

  have seed_pos (k : ℕ) : 0  <  seed k := by
    apply Nat.pos_of_ne_zero
    apply Finset.lcm_ne_zero_iff.mpr
    intro i hi he
    have hh : 0  <  i := (Finset.mem_Ico.mp hi).1
    have := nines_len hh
    simp [he] at this
    omega

  have seed_member {m k h : ℕ} (hm : 0 < m) (hs : seed k ∣ m) (hh : 0 < h) (hk : h < k) :
      nines h ∈ m.divisors :=
    Nat.mem_divisors.mpr ⟨(Finset.dvd_lcm (f:=nines) (Finset.mem_Ico.mpr ⟨hh,hk⟩)).trans hs,hm.ne'⟩

  have two_modes {k m : ℕ} (hm : 0 < m) (hMay : ClusterAt k)
      (hPref : PrefixClass) (hSuf : SuffixApart) (B : ℕ) :
      (∃ p : ℕ, B < p ∧ p.Prime ∧ count (m*p)=count m) ∧
      (seed k ∣ m → ∃ p : ℕ, B < p ∧ p.Prime ∧ count (m*p)=count m+1) := by
    classical
    obtain ⟨t,ht,⟨a,b,hab,ha,hb⟩,hL,hR⟩ := filtered_tuple hm hMay hPref hSuf B
    let J := (Finset.range k).filter (fun j => (ev (chain j) t).Prime)
    have ih (j : ℕ) : j∈J ↔ j < k ∧ (ev (chain j) t).Prime := by simp [J]
    have haJ := (ih a.val).mpr ⟨a.isLt,ha⟩
    have hbJ := (ih b.val).mpr ⟨b.isLt,hb⟩
    have hJ : J.Nonempty := ⟨a.val,haJ⟩
    let j := J.max' hJ
    have hjJ : j ∈ J := Finset.max'_mem J hJ
    have ⟨hjk,hjp⟩ := (ih j).mp hjJ
    have hBJ : B  <  ev (chain j) t := ((le_max_left B m).trans_lt ht).trans_le (chain_ge j t)
    have hmJ : m  <  ev (chain j) t := ((le_max_right B m).trans_lt ht).trans_le (chain_ge j t)
    constructor
    · refine ⟨ev (chain j) t,hBJ,hjp,?_⟩
      refine (count_extension hm hjp hmJ ∅ (Finset.empty_subset _) ?_ (hR j hjk)).trans (by simp)
      intro u hu v hv
      simp only [Finset.notMem_empty, and_false, iff_false]
      intro hp
      obtain ⟨_,l,hl,hjl,_,hprime⟩ := (hL j hjk u hu v hv).mp hp
      exact (not_le_of_gt hjl) (Finset.le_max' J l ((ih l).mpr ⟨hl,hprime⟩))
    · intro hs
      let T := J.erase j
      have hab' : a.val  <  b.val := hab
      have hb' : b.val  ≤  j := Finset.le_max' J b.val hbJ
      have hT : T.Nonempty := ⟨a.val,Finset.mem_erase.mpr ⟨by omega,haJ⟩⟩
      let i := T.max' hT
      have hiT : i ∈ T := Finset.max'_mem T hT
      obtain ⟨hne,hiJ⟩ := Finset.mem_erase.mp hiT
      have hij : i < j := lt_of_le_of_ne (Finset.le_max' J i hiJ) hne
      obtain ⟨hik,hip⟩ := (ih i).mp hiJ
      have hunique (l : ℕ) (hl : l∈J) (hil : i < l) : l=j := by
        by_contra hn
        exact (not_le_of_gt hil) (Finset.le_max' T l (Finset.mem_erase.mpr ⟨hn,hl⟩))
      have hBI := ((le_max_left B m).trans_lt ht).trans_le (chain_ge i t)
      have hmI := ((le_max_right B m).trans_lt ht).trans_le (chain_ge i t)
      have hv := seed_member hm hs (show 0 < j-i by omega) (show j-i < k by omega)
      refine ⟨ev (chain i) t,hBI,hip,?_⟩
      refine (count_extension hm hip hmI {nines (j-i)} (Finset.singleton_subset_iff.mpr hv)
        ?_ (hR i hik)).trans (by simp)
      intro u hu v hv'
      rw [hL i hik u hu v hv']
      simp only [Finset.mem_singleton]
      constructor
      · rintro ⟨rfl,l,hl,hil,hv'',hprime⟩
        have := hunique l ((ih l).mpr ⟨hl,hprime⟩) hil
        exact ⟨rfl,by simpa [this] using hv''⟩
      · rintro ⟨rfl,rfl⟩
        exact ⟨rfl,j,hjk,hij,rfl,hjp⟩

  have repeat_infinite (repeatAt : ∀ (m : ℕ), 0 < m → ∀ B : ℕ,
      ∃ p : ℕ, B < p ∧ p.Prime ∧ count (m*p)=count m) {n m : ℕ}
      (hm : 0 < m) (he : count m=n) :
      {a : ℕ | 0 < a ∧ count a=n}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro B
    obtain ⟨p,hB,hp,hc⟩ := repeatAt m hm B
    have h₁ := Nat.mul_le_mul_right p (show 1 ≤ m by omega)
    simp only [one_mul] at h₁
    exact ⟨m*p,⟨Nat.mul_pos hm hp.pos,hc.trans he⟩,hB.trans_le h₁⟩

  have attain_from {k w : ℕ} (hMay : ClusterAt k) (hPref : PrefixClass)
      (hSuf : SuffixApart) (hw : 0 < w) (hs : seed k ∣ w) (n : ℕ) (hn : count w ≤ n) :
      ∃ m : ℕ, 0 < m ∧ w ∣ m ∧ count m = n := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
    induction d with
    | zero => exact ⟨w,hw,dvd_rfl,by simp⟩
    | succ d ih =>
      obtain ⟨m,hm,hd,hcount⟩ := ih (by omega)
      obtain ⟨p,_,hp,he⟩ := (two_modes hm hMay hPref hSuf 0).2 (hs.trans hd)
      exact ⟨m*p,Nat.mul_pos hm hp.pos,hd.trans (dvd_mul_right ..),by omega⟩


  let clusterSize := sInf {k : ℕ | 2 ≤ k ∧ ClusterAt k}

  have cluster_spec (h : MaynardDyadic) : 2 ≤ clusterSize ∧ ClusterAt clusterSize :=
    Nat.sInf_mem (s:={k : ℕ | 2 ≤ k ∧ ClusterAt k}) h

  have all_results (hPref : PrefixClass) (hSuf : SuffixApart) (hm : MaynardDyadic) :
      (∀ m : ℕ, 0 < m → ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧ count (m*p)=count m) ∧
      (∀ w : ℕ, 0 < w → seed clusterSize ∣ w → ∀ n : ℕ, count w ≤ n →
         {a : ℕ | 0 < a ∧ w ∣ a ∧ count a=n}.Infinite) := by
    have hc := (cluster_spec hm).2
    constructor
    · intro m hm' B
      exact (two_modes hm' hc hPref hSuf B).1
    · intro w hw hsw n hn
      obtain ⟨m,hmp,hd,hcount⟩ := attain_from hc hPref hSuf hw hsw n hn
      apply Set.infinite_of_forall_exists_gt
      intro B
      obtain ⟨p,hB,hp,hpc⟩ := (two_modes hmp hc hPref hSuf B).1
      have hh := Nat.mul_le_mul_right p (show 1 ≤ m by omega)
      simp only [one_mul] at hh
      exact ⟨m*p,⟨Nat.mul_pos hmp hp.pos,hd.trans (dvd_mul_right ..),hpc.trans hcount⟩,hB.trans_le hh⟩


  /- Unit-multiplier argument supplied by Goedel-Prover-V2-8B and shortened here. -/
  have unit_factor (u b v : ℕ) (hu : 0 < u) (hv : v < b) (h : u*b-v=1) :
      u=1 ∧ v=b-1 := by
    have he : u*b = v+1 := by omega
    have hu₁ : u ≤ 1 := by
      by_contra! h₂
      have := Nat.mul_le_mul_right b (show 2 ≤ u by omega)
      omega
    obtain rfl : u=1 := by omega
    simpa using (show v=b-1 by simp at he; omega)

  have prefix_det (a x y v : ℕ) (hv : v ≤ a) (hx : 0 < x) (hy : 0 < y)
      (h : a*x*(y-1) = y*(a*(x-1)+v)) :
      a*x = (a-v)*y ∧ a*(x-1)+v = (a-v)*(y-1) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hv
    obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx.ne'
    obtain ⟨y,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hy.ne'
    simp only [Nat.succ_sub_one,Nat.add_sub_cancel_left] at *
    constructor <;> nlinarith only [h]

  have prefix_proportional {i j u v : ℕ} (hu : 0 < u) (hv : 0 < v)
      (h : (u * scale (Nat.digits 10 v).length * scale i) * nines j =
        scale j * (u * scale (Nat.digits 10 v).length * nines i + v)) :
      (∃ e : ℕ, 1 < e ∧ u * scale (Nat.digits 10 v).length * scale i = e * scale j ∧
        u * scale (Nat.digits 10 v).length * nines i + v = e * nines j) ∨
      (i < j ∧ u = 1 ∧ v = nines (j-i)) := by
    let d := (Nat.digits 10 v).length
    let a := u*scale d
    have b : v < scale d := Nat.lt_base_pow_length_digits (b:=10) (m:=v) (by decide)
    have va : v<a := b.trans_le (by
      change scale d ≤ u*scale d
      nth_rw 1 [←one_mul (scale d)]
      exact Nat.mul_le_mul_right _ hu)
    have px : 0<scale i := by unfold scale; positivity
    have py : 0<scale j := by unfold scale; positivity
    obtain ⟨A,B⟩ := prefix_det a (scale i) (scale j) v va.le px py h
    by_cases large : 1<a-v
    · exact Or.inl ⟨a-v,large,A,B⟩
    have unit : a-v=1 := by omega
    obtain ⟨u1,bv⟩ := unit_factor u (scale d) v hu b unit
    rw [unit,one_mul] at A
    have ah : 1<a := by omega
    have strict : scale i < scale j := by
      rw [←A]
      have mul := Nat.mul_lt_mul_of_pos_right ah px
      simpa using mul
    have ij : i<j := by
      by_contra! hji
      have mono : 10^j≤(10:ℕ)^i := Nat.pow_le_pow_right (by decide) hji
      exact (not_lt_of_ge mono) strict
    have fac : scale j = scale (j-i)*scale i := by
      unfold scale
      rw [←pow_add,Nat.sub_add_cancel ij.le]
    have aa : a = scale (j-i) := by
      rw [fac] at A
      exact Nat.eq_of_mul_eq_mul_right px A
    right
    refine ⟨ij,u1,?_⟩
    have ad : a=scale d := by simp [a,u1]
    rw [←ad,aa] at bv
    exact bv

  have suffix_slope (v s t b : ℕ) (hs : 0 < s) (ht : 0 < t) (hb : v < b) :
      (v*s)*(t-1) < t*(b+v*(s-1)) := by
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    simp only [Nat.succ_sub_one]
    have lt := Nat.mul_lt_mul_of_pos_left hb (Nat.succ_pos t)
    nlinarith
  have digit_dominance (i e v u : ℕ) (hu : 0 < u) :
      v < u * scale (i + (Nat.digits 10 v).length + e) := by
    have h := Nat.lt_base_pow_length_digits (b:=10) (m:=v) (by decide)
    apply lt_of_lt_of_le h
    simp only [scale,pow_add]
    calc
      10 ^ (Nat.digits 10 v).length ≤ (u * 10^i * 10^e) * 10 ^ (Nat.digits 10 v).length := by
        nth_rw 1 [←one_mul (10 ^ (Nat.digits 10 v).length)]
        have hpos : 0 < u * 10^i * 10^e := by positivity
        exact Nat.mul_le_mul_right _ hpos
      _ = _ := by ring

  have suffix_nonproportional (i j e : ℕ) {u v : ℕ} (hu : 0 < u) :
      (v*scale i)*nines j ≠ scale j * (u*scale (i+(Nat.digits 10 v).length+e) + v*nines i) :=
    (suffix_slope v (scale i) (scale j) _ (scale_pos i) (scale_pos j) (digit_dominance i e v u hu)).ne


  have prefix_classified : PrefixClass :=
    fun hu hv h => prefix_proportional hu hv h

  have suffix_apart : SuffixApart :=
    by
    intro i j e u v hu
    exact suffix_nonproportional i j e hu


  have hr := all_results prefix_classified suffix_apart hmay
  refine ⟨seed_pos clusterSize,hr.1,hr.2,?_⟩
  intro m hm hs B
  exact (two_modes hm (cluster_spec hmay).2 prefix_classified suffix_apart B).2 hs

private theorem close_finite {w : ℕ} (hw : 0 < w)
    (hrepeat : ∀ m : ℕ, 0 < m → ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧ count (m*p)=count m)
    (hco : ∀ a : ℕ, 0 < a → w ∣ a → ∀ n : ℕ, count a ≤ n →
      {b : ℕ | 0 < b ∧ a ∣ b ∧ count b=n}.Infinite)
    (hsmall : ∀ n : ℕ, 1 ≤ n → n < count w → ∃ m : ℕ, 0 < m ∧ count m=n) :
    (∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, 0 < m ∧ count m=n) ∧
      ∀ n : ℕ, 1 ≤ n → {m : ℕ | 0 < m ∧ count m=n}.Infinite := by
  have exist (n : ℕ) (hn : 1 ≤ n) : ∃ m : ℕ, 0 < m ∧ count m=n := by
    by_cases h : n < count w
    · exact hsmall n hn h
    · obtain ⟨m,hm⟩ := (hco w hw dvd_rfl n (by omega)).nonempty
      exact ⟨m,hm.1,hm.2.2⟩
  refine ⟨exist,?_⟩
  intro n hn
  obtain ⟨m,hmp,he⟩ := exist n hn
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨p,hB,hp,hpc⟩ := hrepeat m hmp B
  have hh := Nat.mul_le_mul_right p (show 1 ≤ m by omega)
  simp only [one_mul] at hh
  exact ⟨m*p,⟨Nat.mul_pos hmp hp.pos,hpc.trans he⟩,hB.trans_le hh⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a309460.main := by
  intro hmay hsmall
  have hc := cofinite_reduction hmay
  exact close_finite hc.1 hc.2.1 hc.2.2.1 hsmall

end OMA.R_oeis_a309460_R1
