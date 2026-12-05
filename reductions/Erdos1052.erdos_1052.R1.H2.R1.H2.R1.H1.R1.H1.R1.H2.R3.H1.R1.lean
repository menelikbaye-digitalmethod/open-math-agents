import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R3

/-!
Bound the number of simple odd prime factors by two independent quantities.
One counts the large simple primes q for which every odd prime factor of
q+1 repeats in n. The other bounds the length of a chain obtained by
following the least odd prime factor outside the repeated support.
At most eight additional chains can descend below 5057.

For any cutoff X, the proof also gives the explicit estimate
(1 + floor(log₂ X))^(|S|+2) on the number of all simple odd primes below X.
The chain count uses the injectivity forced by the unitary balance.
-/

/- Completeness of a computable candidate set for the simple prime factors below a cutoff. -/

namespace Erdos1052Cutoff
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

/-- All bounded products of the indicated prime powers. The first coordinate
is the prime and the second coordinate is its largest allowed exponent. -/
private def products (V : ℕ) : List (ℕ × ℕ) → List ℕ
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

/- Counting an injective forest of decreasing prime-divisor chains. -/
namespace Erdos1052PathCount

private def layer (P : Finset ℕ) (g : ℕ → ℕ) : ℕ → Finset ℕ
  | 0 => P.filter (fun q ↦ g q ∉ P)
  | k+1 => P.filter (fun q ↦ g q ∈ layer P g k)

theorem layer_sub (P : Finset ℕ) (g : ℕ → ℕ) (k : ℕ) : layer P g k ⊆ P := by
  cases k <;> exact Finset.filter_subset _ _

theorem layer_card {P : Finset ℕ} {g : ℕ → ℕ}
    (inj : ∀ q ∈ P, ∀ r ∈ P, g q ∈ P → g q = g r → q=r) (k : ℕ) :
    (layer P g k).card ≤ (layer P g 0).card := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    apply le_trans _ ih
    apply Finset.card_le_card_of_injOn g
    · intro q hq
      exact (Finset.mem_filter.mp hq).2
    · intro q hq r hr eq
      obtain ⟨mem,child⟩ := Finset.mem_filter.mp hq
      exact inj q mem r (Finset.mem_filter.mp hr).1 (layer_sub P g k child) eq

theorem in_layer {P : Finset ℕ} {g : ℕ → ℕ} (dec : ∀ q ∈ P, g q ∈ P → g q < q) :
    ∀ q ∈ P, ∃ k, q ∈ layer P g k := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro hq
    by_cases c : g q ∈ P
    · obtain ⟨k,hk⟩ := ih (g q) (dec q hq c) c
      exact ⟨k+1,Finset.mem_filter.mpr ⟨hq,hk⟩⟩
    · exact ⟨0,Finset.mem_filter.mpr ⟨hq,c⟩⟩

theorem card_of_depth {P : Finset ℕ} {g : ℕ → ℕ} {D : ℕ}
    (inj : ∀ q ∈ P, ∀ r ∈ P, g q ∈ P → g q = g r → q=r)
    (dec : ∀ q ∈ P, g q ∈ P → g q < q)
    (length : ∀ k, (layer P g k).Nonempty → k ≤ D) : P.card ≤ (D+1)*(layer P g 0).card := by
  have cov : P ⊆ (Finset.range (D+1)).biUnion (layer P g) := by
    intro q hq
    obtain ⟨k,hk⟩ := in_layer dec q hq
    exact Finset.mem_biUnion.mpr ⟨k,Finset.mem_range.mpr (Nat.lt_succ_of_le (length k ⟨q,hk⟩)),hk⟩
  calc P.card ≤ _ := Finset.card_le_card cov
       _ ≤ ∑ k ∈ Finset.range (D+1), (layer P g k).card := Finset.card_biUnion_le
       _ ≤ ∑ _k ∈ Finset.range (D+1), (layer P g 0).card :=
          Finset.sum_le_sum fun k _ ↦ layer_card inj k
       _ = _ := by simp

theorem layer_size {P : Finset ℕ} {g : ℕ → ℕ} (prime : ∀ q ∈ P, 2 ≤ q)
    (double : ∀ q ∈ P, g q ∈ P → 2*g q ≤ q+1) {k q : ℕ} (mem : q ∈ layer P g k) :
    2^k ≤ q-1 := by
  induction k generalizing q with
  | zero => have h := prime q (layer_sub P g 0 mem); simp; omega
  | succ k ih =>
    obtain ⟨pp,ch⟩ := Finset.mem_filter.mp mem
    have rp := layer_sub P g k ch
    have bound := double q pp rp
    have lo := prime (g q) rp
    have prev := ih ch
    rw [pow_succ]
    omega

theorem chain_of_layer {P : Finset ℕ} {g : ℕ → ℕ} {k q : ℕ} (mem : q ∈ layer P g k) :
    ∃ seq : ℕ → ℕ, seq k=q ∧ (∀ i, i≤k → seq i ∈ P) ∧ (∀ i, i<k → g (seq (i+1)) = seq i) := by
  induction k generalizing q with
  | zero =>
    exact ⟨fun _ ↦ q,rfl,fun _ _ ↦ layer_sub P g _ mem,by simp⟩
  | succ k ih =>
    obtain ⟨hq,ch⟩ := Finset.mem_filter.mp mem
    obtain ⟨previous,last,all,edges⟩ := ih ch
    let seq := fun j ↦ if j = k+1 then q else previous j
    refine ⟨seq,by simp [seq],?_,?_⟩
    · intro i le
      by_cases top : i=k+1
      · simpa [seq,top] using hq
      · simpa [seq,top] using all i (by omega)
    · intro i lt
      by_cases top : i=k
      · subst i
        simpa [seq] using last.symm
      · have a : i+1 ≠ k+1 := by omega
        have b : i ≠ k+1 := by omega
        simpa [seq,top,a,b] using edges i (by omega)

end Erdos1052PathCount

/- The ordinary prime factors below a cutoff form injective chains with smooth successors at their endpoints. -/

namespace Erdos1052PathCount
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

private def ordinary (n X : ℕ) := (n.primeFactors.erase 2).filter (fun q ↦ n.factorization q=1 ∧ q<X)
private def terminals (n : ℕ) (S : Finset ℕ) (X : ℕ) :=
  (ordinary n X).filter (fun q ↦ (q+1).primeFactors ⊆ insert 2 S)

private structure Forest (P : Finset ℕ) (g : ℕ → ℕ) (R : Finset ℕ) : Prop where
  prime : ∀ q ∈ P, q.Prime ∧ q ≠ 2
  roots : layer P g 0 ⊆ R
  injective : ∀ q ∈ P, ∀ r ∈ P, g q ∈ P → g q=g r → q=r
  double : ∀ q ∈ P, g q ∈ P → 2*g q≤q+1
  divides : ∀ q ∈ P, g q ∣ q+1

theorem forest {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n) (two : 2 ∣ n) (X : ℕ) :
    ∃ g, Forest (ordinary n X) g (terminals n S X) ∧
      ∀ q r : ℕ, r.Prime → r ≠ 2 → r ∉ S → r ∣ q+1 → g q ≤ r := by
  obtain ⟨K,K',P,hP,hK,_,_,E,pm⟩ := setup7 h hs two
  obtain ⟨cl,_,uni,_⟩ := facts hP hK E
  obtain ⟨g,hg⟩ := exists_child S
  have members (q) : q ∈ ordinary n X ↔ q ∈ P ∧ q<X := by
    constructor
    · intro mem
      obtain ⟨q0,e,lt⟩ := Finset.mem_filter.mp mem
      obtain ⟨ne,pf⟩ := Finset.mem_erase.mp q0
      obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp pf
      have ns : q ∉ S := by
        intro qs
        have large := (pr.pow_dvd_iff_le_factorization h.2.ne').mp ((hs q).mp qs).2.2
        omega
      exact ⟨(pm q).mpr ⟨pr,ne,dv,ns⟩,lt⟩
    · rintro ⟨mem,lt⟩
      obtain ⟨pr,ne,dv,ns⟩ := (pm q).mp mem
      have pf := Nat.mem_primeFactors.mpr ⟨pr,dv,h.2.ne'⟩
      have one : 1 ≤ n.factorization q := (pr.pow_dvd_iff_le_factorization h.2.ne').mp (by simpa using dv : q^1 ∣ n)
      have small : ¬2 ≤ n.factorization q := fun big ↦ ns ((hs q).mpr ⟨pr,ne,(pr.pow_dvd_iff_le_factorization h.2.ne').mpr big⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ne,pf⟩,by omega,lt⟩
  have smallp (q) (hq : q ∈ ordinary n X) := hP q ((members q).mp hq).1
  have child (q) (hq : q ∈ ordinary n X) (not1 : g q ≠ 1) : g q ∈ ordinary n X := by
    obtain ⟨pr,ne,ns⟩ := (hg q).2.2.1 not1
    have edge := (hg q).1
    have size := two_mul_le pr ne (smallp q hq).1 (smallp q hq).2 edge
    have lo := pr.two_le
    obtain ⟨qP,lt⟩ := (members q).mp hq
    exact (members _).mpr ⟨cl _ pr ne ns _ qP edge,by omega⟩
  refine ⟨g,⟨smallp,?_,?_,?_,fun q _ ↦ (hg q).1⟩,fun q ↦ (hg q).2.2.2⟩
  · intro q hq
    obtain ⟨qp,out⟩ := Finset.mem_filter.mp hq
    have one : g q = 1 := by by_contra no; exact out (child q qp no)
    apply Finset.mem_filter.mpr
    refine ⟨qp,?_⟩
    intro r hr
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hr
    by_cases eq : r=2
    · exact Finset.mem_insert.mpr (Or.inl eq)
    · exact Finset.mem_insert.mpr (Or.inr ((hg q).2.1 one r pr eq dv))
  · intro q hq r hr ch eq
    have not1 := (smallp (g q) ch).1.ne_one
    obtain ⟨pr,ne,ns⟩ := (hg q).2.2.1 not1
    exact uni _ pr ne ns q ((members q).mp hq).1 r ((members r).mp hr).1 (hg q).1 (eq ▸ (hg r).1)
  · intro q hq ch
    exact two_mul_le (smallp _ ch).1 (smallp _ ch).2 (smallp _ hq).1 (smallp _ hq).2 (hg q).1

theorem strict {P R : Finset ℕ} {g : ℕ → ℕ} (f : Forest P g R) (q) (hq : q ∈ P) (ch : g q ∈ P) : g q < q := by
  have := f.double q hq ch
  have := (f.prime _ ch).1.two_le
  omega

theorem cardinal_from_chains {P R : Finset ℕ} {g : ℕ → ℕ} (f : Forest P g R) {D : ℕ}
    (chain : ∀ k (seq : ℕ → ℕ), (∀ i, i≤k → seq i ∈ P) →
      (∀ i, i<k → seq i < seq (i+1) ∧ seq i ∣ seq (i+1)+1 ∧ g (seq (i+1)) = seq i) → k≤D) :
    P.card ≤ (D+1)*R.card := by
  refine (card_of_depth f.injective (strict f) ?_).trans (Nat.mul_le_mul_left _ (Finset.card_le_card f.roots))
  intro k nonempty
  obtain ⟨q,hq⟩ := nonempty
  obtain ⟨seq,_,mem,edges⟩ := chain_of_layer hq
  apply chain k seq mem
  intro i lt
  have hi := mem (i+1) (by omega)
  have parent := mem i (by omega)
  have edge := edges i lt
  have ch : g (seq (i+1)) ∈ P := edge ▸ parent
  exact ⟨edge ▸ strict f _ hi ch,edge ▸ f.divides _ hi,edge⟩

end Erdos1052PathCount

/- A uniform-in-the-cutoff bound for any fixed support size. -/
namespace Erdos1052PathCount
open Erdos1052Cutoff

private theorem flat_bound {α β : Type*} (L : List α) (f : α → List β) (b : ℕ)
    (each : ∀ x ∈ L, (f x).length ≤ b) : (L.flatMap f).length ≤ L.length*b := by
  induction L with
  | nil => simp
  | cons a l h =>
    have p := each a (List.mem_cons_self ..)
    have rest := h (fun x hx ↦ each x (List.mem_cons_of_mem _ hx))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    omega

theorem products_count (V h : ℕ) (L : List ℕ) :
    (products V (L.map (fun r ↦ (r,h)))).length ≤ (h+1)^L.length := by
  induction L with
  | nil => simp [products]
  | cons r L ih =>
    let A := products V (L.map (fun t ↦ (t,h)))
    let f := fun j : ℕ ↦ (A.map (fun u ↦ r^j*u)).filter (fun u ↦ u ≤ V)
    have sizes (j) (_ : j ∈ List.range (h+1)) : (f j).length ≤ (h+1)^L.length := by
      apply le_trans (List.length_filter_le ..)
      simpa only [List.length_map] using ih
    have up := flat_bound (List.range (h+1)) f _ sizes
    change ((List.range (h+1)).flatMap f).length ≤ (h+1)^(L.length+1)
    simpa only [List.length_range,pow_succ,Nat.mul_comm] using up

theorem roots_count (n X : ℕ) (S : Finset ℕ) :
    (terminals n S X).card ≤ (Nat.log 2 X + 1)^(S.card+1) := by
  let H := Nat.log 2 X
  let L := 2 :: S.toList
  let C := products X (L.map (fun r ↦ (r,H)))
  have cover (q) (hq : q ∈ terminals n S X) : q+1 ∈ C := by
    obtain ⟨mem,sup⟩ := Finset.mem_filter.mp hq
    have x : q<X := (Finset.mem_filter.mp mem).2.2
    apply products_complete _ _ (by omega) (by omega)
    intro r pr dv
    have active := sup (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩)
    have rl : r ∈ L := by simpa [L] using active
    refine ⟨H,List.mem_map.mpr ⟨r,rl,rfl⟩,?_⟩
    apply Nat.le_log_of_pow_le (by decide : 1<2)
    have f := Nat.pow_le_pow_left pr.two_le ((q+1).factorization r)
    exact f.trans ((Nat.le_of_dvd (by omega : 0<q+1) (Nat.ordProj_dvd (q+1) r)).trans (by omega))
  have size : (terminals n S X).card ≤ C.toFinset.card := by
    apply Finset.card_le_card_of_injOn (fun q ↦ q+1)
    · exact fun q hq ↦ List.mem_toFinset.mpr (cover q hq)
    · intro q _ r _ eq
      exact Nat.add_right_cancel eq
  have x := size.trans ((List.toFinset_card_le C).trans (products_count X H L))
  simpa [L,H] using x

theorem polylog_bound {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n) (two : 2 ∣ n) (X : ℕ) :
    (ordinary n X).card ≤ (Nat.log 2 X + 1)^(S.card+2) := by
  obtain ⟨g,f,_⟩ := forest h hs two X
  let P := ordinary n X
  have depth (k) (mem : (layer P g k).Nonempty) : k ≤ Nat.log 2 X := by
    obtain ⟨q,hq⟩ := mem
    have bound := layer_size (fun r (hr : r ∈ P) ↦ (f.prime r hr).1.two_le) f.double hq
    have x : q<X := (Finset.mem_filter.mp (layer_sub P g k hq)).2.2
    exact Nat.le_log_of_pow_le (by decide) (bound.trans (by omega))
  have width := (Finset.card_le_card f.roots).trans (roots_count n X S)
  have total := (card_of_depth f.injective (strict f) depth).trans (Nat.mul_le_mul_left _ width)
  simpa only [pow_succ _ (S.card+1),Nat.mul_comm] using total

end Erdos1052PathCount

/- When a prime-divisor chain leaves the interval, its first smaller prime determines the chain uniquely. -/

namespace Erdos1052PathCount

private def highPart (P : Finset ℕ) (B : ℕ) := P.filter (fun q ↦ B ≤ q)

theorem high_count {P R C : Finset ℕ} {B D : ℕ} {g : ℕ → ℕ} (f : Forest P g R)
    (small : ∀ q ∈ P, q<B → q∈C)
    (chain : ∀ k (seq : ℕ → ℕ), (∀ i, i≤k → seq i ∈ highPart P B) →
      (∀ i, i<k → seq i < seq (i+1) ∧ seq i ∣ seq (i+1)+1 ∧ g (seq (i+1)) = seq i) → k≤D) :
    (highPart P B).card ≤ (D+1)*((highPart R B).card+C.card) := by
  classical
  let U := highPart P B
  have sub : U ⊆ P := Finset.filter_subset _ _
  let V := layer U g 0
  let T := V.filter (fun q ↦ g q ∈ P)
  have count : T.card ≤ C.card := by
    apply Finset.card_le_card_of_injOn g
    · intro q hq
      obtain ⟨v,cp⟩ := Finset.mem_filter.mp hq
      have out := (Finset.mem_filter.mp v).2
      apply small (g q) cp
      by_contra! big
      exact out (Finset.mem_filter.mpr ⟨cp,big⟩)
    · intro q hq r hr eq
      obtain ⟨v,cp⟩ := Finset.mem_filter.mp hq
      obtain ⟨v',_⟩ := Finset.mem_filter.mp hr
      exact f.injective q (sub (layer_sub U g 0 v)) r (sub (layer_sub U g 0 v')) cp eq
  have cov : V ⊆ highPart R B ∪ T := by
    intro q hq
    obtain ⟨u,_⟩ := Finset.mem_filter.mp hq
    by_cases cp : g q ∈ P
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq,cp⟩)
    · have qp := sub u
      have rt := f.roots (Finset.mem_filter.mpr ⟨qp,cp⟩)
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨rt,(Finset.mem_filter.mp u).2⟩)
  have rootBound := (Finset.card_le_card cov).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left count _))
  have restricted : Forest U g V :=
    ⟨fun q hq ↦ f.prime q (sub hq),Finset.Subset.rfl,
      fun q hq r hr cp eq ↦ f.injective q (sub hq) r (sub hr) (sub cp) eq,
      fun q hq cp ↦ f.double q (sub hq) (sub cp),fun q hq ↦ f.divides q (sub hq)⟩
  exact (cardinal_from_chains restricted chain).trans (Nat.mul_le_mul_left _ rootBound)

end Erdos1052PathCount

/- Direct forms of the high-prime set, its smooth endpoints, and the dyadic length of a chain. -/
namespace Erdos1052PathCount

private def primeSet (n X : ℕ) :=
  n.primeFactors.filter (fun q ↦ 5057 ≤ q ∧ n.factorization q = 1 ∧ q<X)
private def smoothSet (n : ℕ) (S : Finset ℕ) (X : ℕ) :=
  (primeSet n X).filter (fun q ↦ (q+1).primeFactors ⊆ insert 2 S)
private def core : Finset ℕ := {3,5,7,19,31,223,607,3967}

theorem eq_primes (n X : ℕ) : highPart (ordinary n X) 5057 = primeSet n X := by
  ext q
  simp only [highPart,ordinary,primeSet,Finset.mem_filter,Finset.mem_erase]
  constructor
  · rintro ⟨⟨⟨_,pf⟩,ex,lt⟩,hi⟩
    exact ⟨pf,hi,ex,lt⟩
  · rintro ⟨pf,hi,ex,lt⟩
    exact ⟨⟨⟨by omega,pf⟩,ex,lt⟩,hi⟩

theorem eq_smooth (n : ℕ) (S : Finset ℕ) (X : ℕ) : highPart (terminals n S X) 5057 = smoothSet n S X := by
  ext q
  simp only [highPart,ordinary,terminals,smoothSet,primeSet,Finset.mem_filter,Finset.mem_erase]
  constructor
  · rintro ⟨⟨⟨⟨_,pf⟩,ex,lt⟩,su⟩,hi⟩
    exact ⟨⟨pf,hi,ex,lt⟩,su⟩
  · rintro ⟨⟨pf,hi,ex,lt⟩,su⟩
    exact ⟨⟨⟨⟨by omega,pf⟩,ex,lt⟩,su⟩,hi⟩

theorem length_growth {P R : Finset ℕ} {g : ℕ → ℕ} (f : Forest P g R) (seq : ℕ → ℕ) (k : ℕ)
    (mem : ∀ i, i≤k → seq i ∈ P) (edges : ∀ i, i<k → g (seq (i+1))=seq i) :
    2^k*(seq 0-1) ≤ seq k-1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have v := ih (fun i hi ↦ mem i (by omega)) (fun i hi ↦ edges i (by omega))
    have last := mem (k+1) (by omega)
    have prev := mem k (by omega)
    have edge := edges k (by omega)
    have grow := f.double (seq (k+1)) last (edge ▸ prev)
    rw [edge] at grow
    have pos := (f.prime _ prev).1.two_le
    rw [pow_succ,Nat.mul_right_comm]
    omega

theorem known_below {n X q : ℕ} (hq : q ∈ ordinary n X) (b : q < 5057)
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607 ∨ q=3967) : q ∈ core := by
  obtain ⟨ne,pf⟩ := Finset.mem_erase.mp (Finset.mem_filter.mp hq).1
  obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp pf
  have lists := (small q pr dv b).resolve_left ne
  simpa only [core,Finset.mem_insert,Finset.mem_singleton] using lists

end Erdos1052PathCount

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R3_H1_R1
open Erdos1052PathCount

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967) →
    223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 →
    ((n.primeFactors.filter (fun p ↦ 5057 ≤ p ∧ n.factorization p = 1 ∧ p < ((padicValNat 2 n + 2)^2))).filter (fun p ↦ (p+1).primeFactors ⊆ insert 2 S)).card ≤ (Nat.log 2 ((padicValNat 2 n + 2)^2) + 1)^(S.card+1) →
    ((n.primeFactors.filter (fun p ↦ 5057 ≤ p ∧ n.factorization p = 1 ∧ p < ((padicValNat 2 n + 2)^2))).filter (fun p ↦ (p+1).primeFactors ⊆ insert 2 S)).card ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967) →
    223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 →
    (n.primeFactors.filter (fun p ↦ 5057 ≤ p ∧ n.factorization p = 1 ∧ p < ((padicValNat 2 n + 2)^2))).card ≤ (Nat.log 2 ((padicValNat 2 n + 2)^2) + 1)^(S.card+2) →
    ∀ k : ℕ, ∀ seq : ℕ → ℕ, (∀ i, i ≤ k → seq i ∈ (n.primeFactors.filter (fun p ↦ 5057 ≤ p ∧ n.factorization p = 1 ∧ p < ((padicValNat 2 n + 2)^2)))) →
    (∀ i, i < k → seq i < seq (i+1) ∧ seq i ∣ seq (i+1)+1 ∧
      ∀ r ∈ (seq (i+1)+1).primeFactors, r ≠ 2 → r ∉ S → seq i ≤ r) →
    2^k*(seq 0-1) ≤ seq k-1 → k ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R3.H1 := by
  classical
  rintro ⟨A,hA⟩ ⟨D,hD⟩
  refine ⟨(D+1)*(A+8),?_⟩
  intro n hn ns S hs adm cap m h3 h5 h7 h19 N v res h31 small h223 h607 h3967 a thin
  let X := (padicValNat 2 n+2)^2
  have two : 2 ∣ n := dvd_of_one_le_padicValNat ((by decide : 1 ≤ 48).trans a)
  obtain ⟨g,f,minimal⟩ := forest hn hs two X
  have subroots : highPart (terminals n S X) 5057 ⊆ terminals n S X := Finset.filter_subset _ _
  have subprimes : highPart (ordinary n X) 5057 ⊆ ordinary n X := Finset.filter_subset _ _
  have wr := (Finset.card_le_card subroots).trans (roots_count n X S)
  have wp := (Finset.card_le_card subprimes).trans (polylog_bound hn hs two X)
  rw [eq_smooth] at wr
  rw [eq_primes] at wp
  have rootCap := hA n hn ns S hs adm cap m h3 h5 h7 h19 N v res h31 small h223 h607 h3967 a thin wr
  have long := hD n hn ns S hs adm cap m h3 h5 h7 h19 N v res h31 small h223 h607 h3967 a thin wp
  have rootBound : (highPart (terminals n S X) 5057).card ≤ A := by rw [eq_smooth]; exact rootCap
  have cnt : core.card = 8 := by decide +kernel
  have lowbound : ∀ q ∈ ordinary n X, q<5057 → q∈core := fun _ hq lt ↦ known_below hq lt small
  have bound := high_count (D := D) f lowbound (fun k seq inside edges ↦ by
    apply long k seq
    · intro i hi
      have mem := inside i hi
      rw [eq_primes] at mem
      exact mem
    · intro i hi
      obtain ⟨inc,dv,eq⟩ := edges i hi
      refine ⟨inc,dv,?_⟩
      intro r hr ne out
      obtain ⟨pr,divides,_⟩ := Nat.mem_primeFactors.mp hr
      exact eq ▸ minimal _ r pr ne out divides
    · exact length_growth f seq k (fun i hi ↦ subprimes (inside i hi)) (fun i hi ↦ (edges i hi).2.2))
  rw [cnt] at bound
  rw [eq_primes] at bound
  exact bound.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right rootBound 8))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R3_H1_R1
