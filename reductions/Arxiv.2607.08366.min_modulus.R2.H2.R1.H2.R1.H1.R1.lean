import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1

/-!
For three prime factors, nonunit differences mean every pair agrees in
at least one of the three prime residues. A generating set containing zero
varies in each coordinate. A pair agreeing only in the first coordinate
then forces every point outside that coordinate slice into two cross
patterns. If both occur, all points lie in four residue triples. If only
one occurs, all points lie on three coordinate lines through one triple.
In the four-pattern case, choose half of the elements of each pattern.
There are at least 18 such choices and their sums have the same prime
residues. There are at most 17 representatives of that residue triple,
so two equal-sized subsets have equal sums, contradicting validity.
-/

namespace OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H1_R1

open Finset
open Arxiv.«2607.08366»

private def Cross {α : Type} (f g h : α → ℕ) (u v : α) : Prop :=
  f u = f v ∧ g u ≠ g v ∧ h u ≠ h v

private def Axes {α : Type} (A : Finset α) (f g h : α → ℕ) : Prop :=
  ∃ a b c : ℕ, ∀ x ∈ A,
    (f x = a ∧ g x = b) ∨ (f x = a ∧ h x = c) ∨ (g x = b ∧ h x = c)

private def Four {α : Type} (A : Finset α) (f g h : α → ℕ) : Prop :=
  ∃ a a' b b' c c' : ℕ, ∀ x ∈ A,
    (f x = a ∧ g x = b ∧ h x = c) ∨
    (f x = a ∧ g x = b' ∧ h x = c') ∨
    (f x = a' ∧ g x = b ∧ h x = c') ∨
    (f x = a' ∧ g x = b' ∧ h x = c)

private theorem cross_exists {α : Type} (A : Finset α) (f g h : α → ℕ)
    {zero : α} (hz : zero ∈ A)
    (hf : ∃ u ∈ A, f u ≠ f zero) (hg : ∃ v ∈ A, g v ≠ g zero)
    (adj : ∀ u ∈ A, ∀ v ∈ A, f u = f v ∨ g u = g v ∨ h u = h v) :
    ∃ u ∈ A, ∃ v ∈ A, Cross f g h u v ∨ Cross g f h u v ∨ Cross h f g u v := by
  by_contra hex
  have no u (hu : u ∈ A) v (hv : v ∈ A) :
      ¬ (Cross f g h u v ∨ Cross g f h u v ∨ Cross h f g u v) :=
    fun hh => hex ⟨u,hu,v,hv,hh⟩
  obtain ⟨u,hu,huf⟩ := hf
  obtain ⟨v,hv,hvg⟩ := hg
  have hu0 := adj u hu zero hz
  have hv0 := adj v hv zero hz
  have hnu := no u hu zero hz
  have hnv := no v hv zero hz
  have huv := no u hu v hv
  simp only [Cross] at hnu hnv huv
  grind

private theorem shape_of_cross {α : Type} (A : Finset α) (f g h : α → ℕ)
    (adj : ∀ u ∈ A, ∀ v ∈ A, f u = f v ∨ g u = g v ∨ h u = h v)
    {u v : α} (hu : u ∈ A) (hv : v ∈ A)
    (hcross : Cross f g h u v) (hvar : ∃ w ∈ A, f w ≠ f u) :
    Axes A f g h ∨ Four A f g h := by
  obtain ⟨hfv,hg,hv'⟩ := hcross
  have off x (hx : x ∈ A) (hn : f x ≠ f u) :
      (g x = g u ∧ h x = h v) ∨ (g x = g v ∧ h x = h u) := by
    have hu' := adj x hx u hu
    have hv'' := adj x hx v hv
    grind
  have axes {b c : ℕ} {w : α} (hw : w ∈ A) (hfw : f w ≠ f u)
      (hgw : g w = b) (hhw : h w = c)
      (honly : ∀ x ∈ A, f x ≠ f u → g x = b ∧ h x = c) :
      Axes A f g h := by
    refine ⟨f u,b,c,?_⟩
    intro x hx
    by_cases hfx : f x = f u
    · have hwx := adj x hx w hw
      grind
    · exact Or.inr (Or.inr (honly x hx hfx))
  by_cases l : ∃ w ∈ A, f w ≠ f u ∧ g w = g u ∧ h w = h v
  · obtain ⟨w,hw,hfw,hgw,hhw⟩ := l
    by_cases r : ∃ z ∈ A, f z ≠ f u ∧ g z = g v ∧ h z = h u
    · obtain ⟨z,hz,hfz,hgz,hhz⟩ := r
      have hwz := adj w hw z hz
      have hsame : f w = f z := by grind
      refine Or.inr ⟨f u, f w, g u, g v, h u, h v, ?_⟩
      intro x hx
      have hxw := adj x hx w hw
      have hxz := adj x hx z hz
      by_cases hfx : f x = f u
      · grind
      · have hh := off x hx hfx
        grind
    · refine Or.inl (axes hw hfw hgw hhw ?_)
      intro x hx hnx
      rcases off x hx hnx with hl | hr
      · exact hl
      · exact (r ⟨x,hx,hnx,hr⟩).elim
  · obtain ⟨w,hw,hfw⟩ := hvar
    have honly (x : α) (hx : x ∈ A) (hfx : f x ≠ f u) :
        g x = g v ∧ h x = h u := by
      rcases off x hx hfx with h | h
      · exact (l ⟨x,hx,hfx,h⟩).elim
      · exact h
    exact Or.inl (axes hw hfw (honly w hw hfw).1 (honly w hw hfw).2 honly)

private def residue {N : ℕ} (p : ℕ) (a : ZMod N) : ℕ := a.val % p

private theorem nonconstant {N p : ℕ} [NeZero N] (hp : p.Prime) (hd : p ∣ N)
    {A : Finset (ZMod N)} (hA : AddSubgroup.closure (A : Set (ZMod N)) = ⊤) :
    ∃ x ∈ A, residue p x ≠ residue p (0 : ZMod N) := by
  let : Fact p.Prime := ⟨hp⟩
  let f := ZMod.castHom hd (ZMod p)
  by_contra! hn
  have hker : (A : Set (ZMod N)) ⊆ f.toAddMonoidHom.ker := by
    intro a ha
    change f a = 0
    rw [← ZMod.natCast_zmod_val a, map_natCast, ZMod.natCast_eq_zero_iff,
      Nat.dvd_iff_mod_eq_zero]
    simpa [residue] using hn a ha
  have hsub : (⊤ : AddSubgroup (ZMod N)) ≤ f.toAddMonoidHom.ker :=
    hA ▸ (AddSubgroup.closure_le _).mpr hker
  have e := hsub (show (1 : ZMod N) ∈ (⊤ : AddSubgroup (ZMod N)) by simp)
  change f 1 = 0 at e
  exact one_ne_zero (by simpa only [map_one] using e)

private theorem residue_agree {N p : ℕ} [NeZero N] (hd : p ∣ N)
    {x y : ZMod N} (h : p ∣ (y-x).val) :
    residue p x = residue p y := by
  let f := ZMod.castHom hd (ZMod p)
  have hzero : f (y-x) = 0 := by
    rw [← ZMod.natCast_zmod_val (y-x), map_natCast, ZMod.natCast_eq_zero_iff]
    exact h
  have he : f x = f y := (sub_eq_zero.mp (by rwa [map_sub] at hzero)).symm
  rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y, map_natCast, map_natCast,
    ZMod.natCast_eq_natCast_iff'] at he
  exact he

private theorem sums_inj_of_valid {N : ℕ} {A : Finset (ZMod N)}
    (hv : IsValidMod A) {B C : Finset (ZMod N)} (hB : B ⊆ A) (hC : C ⊆ A)
    (hc : B.card = C.card) (he : ∑ b ∈ B, b = ∑ c ∈ C, c) : B = C := by
  classical
  let m (x : ZMod N) : ℕ := 1 + (if x ∈ B then 1 else 0) - (if x ∈ C then 1 else 0)
  have pick {R : Type} [AddCommMonoid R] (f : ZMod N → R)
      {D : Finset (ZMod N)} (hD : D ⊆ A) :
      (∑ x ∈ A, if x ∈ D then f x else 0) = ∑ x ∈ D, f x := by
    rw [← sum_filter]
    congr 1
    ext x
    exact mem_filter.trans ⟨And.right,fun hx => ⟨hD hx,hx⟩⟩
  have hcount (x : ZMod N) : m x + (if x ∈ C then 1 else 0) =
      1 + (if x ∈ B then 1 else 0) := by
    by_cases b : x ∈ B <;> by_cases c : x ∈ C <;> simp [m,b,c]
  have hnum := sum_congr (show A = A from rfl) (fun x _ => hcount x)
  rw [sum_add_distrib,sum_add_distrib,pick (fun _ => 1) hC,pick (fun _ => 1) hB] at hnum
  simp only [sum_const,Nat.nsmul_eq_mul,mul_one,hc] at hnum
  have htotal : (∑ x ∈ A, m x) = A.card := by omega
  have hval (x : ZMod N) : (m x : ZMod N)*x + (if x ∈ C then x else 0) =
      x + (if x ∈ B then x else 0) := by
    by_cases b : x ∈ B <;> by_cases c : x ∈ C <;> simp [m,b,c,two_mul]
  have hweighted := sum_congr (show A = A from rfl) (fun x _ => hval x)
  rw [sum_add_distrib,sum_add_distrib,pick (fun x => x) hC,pick (fun x => x) hB] at hweighted
  have hm := hv m htotal (add_right_cancel (by simpa only [id_eq,he] using hweighted))
  ext x
  constructor
  · intro hx
    by_contra hn
    have h := hm x (hB hx)
    simp [m,hx,hn] at h
  · intro hx
    by_contra hn
    have h := hm x (hC hx)
    simp [m,hx,hn] at h

private theorem four_binomials (a b c d : ℕ) (h : a+b+c+d=9) :
    18 ≤ a.choose (a/2)*b.choose (b/2)*c.choose (c/2)*d.choose (d/2) := by
  have verified : (List.range 10).all (fun a => (List.range 10).all (fun b =>
      (List.range 10).all (fun c => let d := 9-(a+b+c)
        !(decide (a+b+c ≤ 9)) ||
        decide (18 ≤ a.choose (a/2)*b.choose (b/2)*c.choose (c/2)*d.choose (d/2))))) = true := by
    decide +kernel
  have ha := List.all_eq_true.mp verified a (List.mem_range.mpr (by omega))
  have hb := List.all_eq_true.mp ha b (List.mem_range.mpr (by omega))
  have hh := List.all_eq_true.mp hb c (List.mem_range.mpr (by omega))
  simpa [show a+b+c ≤ 9 by omega,show 9-(a+b+c) = d by omega] using hh

private theorem prod_three_primes {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) : 30 ≤ p*q*r := by
  have small (s : ℕ) (hs : s.Prime) (h : s < 5) : s=2 ∨ s=3 := by
    have hl := hs.two_le
    interval_cases s
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact ((by decide : ¬ Nat.Prime 4) hs).elim
  have hmax : 5 ≤ p ∨ 5 ≤ q ∨ 5 ≤ r := by
    by_contra! h
    have h₁ := small p hp h.1
    have h₂ := small q hq h.2.1
    have h₃ := small r hr h.2.2
    omega
  have bound (x y z : ℕ) (hx : 5 ≤ x) (hy : 2 ≤ y) (hz : 2 ≤ z) (hne : y ≠ z) :
      30 ≤ x*y*z := by
    by_cases h : 3 ≤ y
    · exact Nat.mul_le_mul (Nat.mul_le_mul hx h) hz
    · exact Nat.mul_le_mul (Nat.mul_le_mul hx hy) (show 3 ≤ z by omega)
  rcases hmax with h | h | h
  · exact bound p q r h hq.two_le hr.two_le hqr
  · simpa [mul_comm q p] using bound q p r h hp.two_le hr.two_le hpr
  · simpa [mul_comm,mul_left_comm,mul_assoc] using bound r p q h hp.two_le hq.two_le hpq

private theorem invalid_four {N p q r : ℕ} [NeZero N]
    (hf : N.primeFactors = {p,q,r}) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hN : N < 504) {A : Finset (ZMod N)} (hA : A.card = 9)
    (hfour : Four A (residue p) (residue q) (residue r)) : ¬ IsValidMod A := by
  classical
  intro hv
  have fac (s : ℕ) (hs : s ∈ N.primeFactors) : s.Prime ∧ s∣N :=
    ⟨Nat.prime_of_mem_primeFactors hs,Nat.dvd_of_mem_primeFactors hs⟩
  obtain ⟨hp,dp⟩ := fac p (by simp [hf])
  obtain ⟨hq,dq⟩ := fac q (by simp [hf])
  obtain ⟨hr,dr⟩ := fac r (by simp [hf])
  let M := p*q*r
  have hM : 30 ≤ M := prod_three_primes hp hq hr hpq hpr hqr
  have hNM : N ≤ 17*M := by omega
  have cpq := (Nat.coprime_primes hp hq).mpr hpq
  have cpr := (Nat.coprime_primes hp hr).mpr hpr
  have cqr := (Nat.coprime_primes hq hr).mpr hqr
  have cprod : (p*q).Coprime r := Nat.Coprime.mul_left cpr cqr
  obtain ⟨a,a',b,b',c,c',hall⟩ := hfour
  let keys : Fin 4 → ℕ×ℕ×ℕ := ![(a,b,c),(a,b',c'),(a',b,c'),(a',b',c)]
  have cases (x : ZMod N) (hx : x∈A) :
      ∃ i : Fin 4, (residue p x,residue q x,residue r x) = keys i := by
    rcases hall x hx with h | h | h | h
    · exact ⟨0, by simpa [keys] using h⟩
    · exact ⟨1, by simpa [keys] using h⟩
    · exact ⟨2, by simpa [keys] using h⟩
    · exact ⟨3, by simpa [keys] using h⟩
  choose! label hlabel using cases
  let part (i : Fin 4) := A.filter (fun x => label x = i)
  have dis : ((univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint part := by
    intro i _ j _ h
    apply disjoint_left.mpr
    intro x hx hy
    exact h ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  have cover : univ.biUnion part = A := by
    ext x
    simp [part]
  have sizes : ∑ i, (part i).card = 9 := by rw [← card_biUnion dis, cover,hA]
  let P := Fintype.piFinset (fun i : Fin 4 => (part i).powersetCard ((part i).card/2))
  have countP : P.card = ∏ i : Fin 4, Nat.choose (part i).card ((part i).card/2) := by
    rw [Fintype.card_piFinset]
    exact prod_congr rfl (fun i _ => card_powersetCard _ _)
  have many : 18 ≤ P.card := by
    have hs : (part 0).card+(part 1).card+(part 2).card+(part 3).card=9 := by
      simpa [Fin.sum_univ_succ,add_assoc] using sizes
    rw [countP]
    simpa [Fin.prod_univ_succ,mul_assoc] using four_binomials _ _ _ _ hs
  obtain ⟨base,hbase⟩ := card_pos.mp (by omega : 0<P.card)
  have choice {T : Fin 4 → Finset (ZMod N)} (hT : T ∈ P) (i : Fin 4) :
      T i ⊆ part i ∧ (T i).card = (part i).card/2 :=
    mem_powersetCard.mp (Fintype.mem_piFinset.mp hT i)
  have disT {T : Fin 4 → Finset (ZMod N)} (hT : T ∈ P) :
      ((univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint T := by
    intro i hi j hj hne
    exact (dis hi hj hne).mono (choice hT i).1 (choice hT j).1
  let combined (T : Fin 4 → Finset (ZMod N)) := univ.biUnion T
  have sub {T : Fin 4 → Finset (ZMod N)} (hT : T ∈ P) : combined T ⊆ A := by
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp ((choice hT i).1 hi)).1
  have total {T : Fin 4 → Finset (ZMod N)} (hT : T ∈ P) :
      (combined T).card = ∑ i : Fin 4, (part i).card/2 := by
    dsimp only [combined]
    rw [card_biUnion (disT hT)]
    exact sum_congr rfl (fun i _ => (choice hT i).2)
  have recover {T : Fin 4 → Finset (ZMod N)} (hT : T ∈ P) (i : Fin 4) :
      (combined T).filter (fun x => label x=i) = T i := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp (mem_filter.mp hx).1
      have hj' := (mem_filter.mp ((choice hT j).1 hj)).2
      have hji := hj'.symm.trans (mem_filter.mp hx).2
      rwa [← hji]
    · intro hx
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,mem_univ _,hx⟩,
        (mem_filter.mp ((choice hT i).1 hx)).2⟩
  let s (T : Fin 4 → Finset (ZMod N)) := ∑ x ∈ combined T, x
  have projected {j : ℕ} (dj : j∣N) (f : Fin 4 → ℕ)
      (hc : ∀ x ∈ A, residue j x = f (label x))
      {T : Fin 4 → Finset (ZMod N)} (hT : T ∈ P) :
      Nat.ModEq j (s T).val (s base).val := by
    let π := ZMod.castHom dj (ZMod j)
    have hom {U : Fin 4 → Finset (ZMod N)} (hU : U ∈ P) :
        π (s U) = ∑ i : Fin 4, ((part i).card/2) • (f i : ZMod j) := by
      dsimp only [s,combined]
      rw [map_sum,sum_biUnion (disT hU)]
      apply sum_congr rfl
      intro i _
      have values (x) (hx : x ∈ U i) : π x = (f i : ZMod j) := by
        obtain ⟨ha,hi⟩ := mem_filter.mp ((choice hU i).1 hx)
        have h := hc x ha
        rw [hi] at h
        rw [← ZMod.natCast_zmod_val x,map_natCast,← ZMod.natCast_mod x.val j]
        exact congrArg (Nat.cast : ℕ → ZMod j) h
      rw [sum_congr rfl values,sum_const,(choice hU i).2]
    have heq := (hom hT).trans (hom hbase).symm
    rw [← ZMod.natCast_zmod_val (s T),← ZMod.natCast_zmod_val (s base),
      map_natCast,map_natCast,ZMod.natCast_eq_natCast_iff] at heq
    exact heq
  have folded {T : Fin 4 → Finset (ZMod N)} (hT : T ∈ P) :
      Nat.ModEq M (s T).val (s base).val := by
    have pp := projected dp (fun i => (keys i).1)
      (fun x hx => congrArg Prod.fst (hlabel x hx)) hT
    have qq := projected dq (fun i => (keys i).2.1)
      (fun x hx => congrArg (fun t => t.2.1) (hlabel x hx)) hT
    have rr := projected dr (fun i => (keys i).2.2)
      (fun x hx => congrArg (fun t => t.2.2) (hlabel x hx)) hT
    exact (Nat.modEq_and_modEq_iff_modEq_mul cprod).mp
      ⟨(Nat.modEq_and_modEq_iff_modEq_mul cpq).mp ⟨pp,qq⟩,rr⟩
  have upper : P.card ≤ (range 17).card := by
    apply card_le_card_of_injOn (fun T => (s T).val/M)
    · intro T _
      exact mem_range.mpr ((Nat.div_lt_iff_lt_mul (by omega : 0<M)).mpr
        ((ZMod.val_lt (s T)).trans_le hNM))
    · intro T hT U hU hq
      change (s T).val/M = (s U).val/M at hq
      have hm : (s T).val%M = (s U).val%M := (folded hT).trans (folded hU).symm
      have eq : s T = s U := by
        apply ZMod.val_injective N
        calc (s T).val = M*((s T).val/M)+(s T).val%M := (Nat.div_add_mod _ _).symm
          _ = M*((s U).val/M)+(s U).val%M := by rw [hq,hm]
          _ = (s U).val := Nat.div_add_mod _ _
      have same : combined T = combined U :=
        sums_inj_of_valid hv (sub hT) (sub hU) ((total hT).trans (total hU).symm) eq
      funext i
      rw [← recover hT i,← recover hU i,same]
  rw [card_range] at upper
  omega


private def OnAxes {α : Type} (A : Finset α) (f g h : α → ℕ) (a b c : ℕ) : Prop :=
  ∀ x ∈ A, (f x = a ∧ g x = b) ∨ (f x = a ∧ h x = c) ∨ (g x = b ∧ h x = c)

private def HasCenter {α : Type} (A : Finset α) (f g h : α → ℕ) (a b c : ℕ) : Prop :=
  ∃ x ∈ A, f x = a ∧ g x = b ∧ h x = c

/-- The center of the three coordinate lines is represented in the set. -/
def H1 : Prop :=
  ∀ N : ℕ, 256 ≤ N → N < 504 → ∀ p q r : ℕ,
    p ≠ q → p ≠ r → q ≠ r → N.primeFactors = {p,q,r} →
    ∀ A : Finset (ZMod N), A.card = 9 → (0 : ZMod N) ∈ A →
    AddSubgroup.closure (A : Set (ZMod N)) = ⊤ →
    (∀ a ∈ A, ∀ b ∈ A, ¬ IsUnit (b-a)) →
    ∀ a b c : ℕ, OnAxes A (residue p) (residue q) (residue r) a b c →
    (HasCenter A (residue p) (residue q) (residue r) a b c) → ¬ IsValidMod A

/-- The center of the three coordinate lines is absent from the set. -/
def H2 : Prop :=
  ∀ N : ℕ, 256 ≤ N → N < 504 → ∀ p q r : ℕ,
    p ≠ q → p ≠ r → q ≠ r → N.primeFactors = {p,q,r} →
    ∀ A : Finset (ZMod N), A.card = 9 → (0 : ZMod N) ∈ A →
    AddSubgroup.closure (A : Set (ZMod N)) = ⊤ →
    (∀ a ∈ A, ∀ b ∈ A, ¬ IsUnit (b-a)) →
    ∀ a b c : ℕ, OnAxes A (residue p) (residue q) (residue r) a b c →
    (¬ HasCenter A (residue p) (residue q) (residue r) a b c) → ¬ IsValidMod A

theorem main : H1 → H2 → OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1.H1 := by
  intro centered offCenter N hlo hhi hn A hA hz hgen hd
  let : NeZero N := ⟨by omega⟩
  obtain ⟨p,q,r,hpq,hpr,hqr,hset⟩ := card_eq_three.mp hn
  have cover {p q r : ℕ} (hs : N.primeFactors = {p,q,r}) :
      ∀ x ∈ A, ∀ y ∈ A, residue p x = residue p y ∨
        residue q x = residue q y ∨ residue r x = residue r y := by
    intro x hx y hy
    have hnu := hd x hx y hy
    rw [← ZMod.natCast_zmod_val (y-x), ZMod.isUnit_iff_coprime] at hnu
    obtain ⟨s,hsP,hsval,hsD⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnu
    have sm := hsP.mem_primeFactors' hsD
    have eq := residue_agree hsD hsval
    rw [hs] at sm
    simp only [mem_insert,mem_singleton] at sm
    rcases sm with rfl | rfl | rfl
    · exact Or.inl eq
    · exact Or.inr (Or.inl eq)
    · exact Or.inr (Or.inr eq)
  have varied (s : ℕ) (hs : s ∈ N.primeFactors) :
      ∃ x ∈ A, residue s x ≠ residue s (0 : ZMod N) :=
    nonconstant (Nat.prime_of_mem_primeFactors hs) (Nat.dvd_of_mem_primeFactors hs) hgen
  have pvar := varied p (by simp [hset])
  have qvar := varied q (by simp [hset])
  have finish {p q r : ℕ} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
      (hs : N.primeFactors = {p,q,r}) {u v : ZMod N}
      (hu : u ∈ A) (hv : v ∈ A)
      (hx : Cross (residue p) (residue q) (residue r) u v) : ¬ IsValidMod A := by
    have hnstar : ∃ a ∈ A, residue p a ≠ residue p u := by
      by_cases he : residue p u = residue p (0 : ZMod N)
      · simpa only [he] using varied p (by simp [hs])
      · exact ⟨0,hz,Ne.symm he⟩
    rcases shape_of_cross A (residue p) (residue q) (residue r) (cover hs) hu hv hx hnstar with h | h
    · obtain ⟨a,b,c,haxes⟩ := h
      by_cases hcen : HasCenter A (residue p) (residue q) (residue r) a b c
      · exact centered N hlo hhi p q r hpq hpr hqr hs A hA hz hgen hd a b c haxes hcen
      · exact offCenter N hlo hhi p q r hpq hpr hqr hs A hA hz hgen hd a b c haxes hcen
    · exact invalid_four hs hpq hpr hqr hhi hA h
  obtain ⟨u,hu,v,hv,h | h | h⟩ :=
    cross_exists A (residue p) (residue q) (residue r) hz pvar qvar (cover hset)
  · exact finish hpq hpr hqr hset hu hv h
  · have hs : N.primeFactors = {q,p,r} := by
      rw [hset]
      ext x
      simp [or_comm, or_left_comm, or_assoc]
    exact finish hpq.symm hqr hpr hs hu hv h
  · have hs : N.primeFactors = {r,p,q} := by
      rw [hset]
      ext x
      simp [or_comm, or_left_comm, or_assoc]
    exact finish hpr.symm hqr.symm hpq hs hu hv h

end OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H1_R1

