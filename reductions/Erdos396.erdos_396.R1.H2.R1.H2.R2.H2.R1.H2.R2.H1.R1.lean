import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R2
import Mathlib

/-! A finite prime-factor test for nine consecutive divisor certificates,
and two estimates for five consecutive integers. Removing the integers with
a prime divisor in the cube-root boundary interval costs zero upper density.
For all other integers, the four-factor packing condition is tested by at
most eight sorted prime factors. The nine-term count is the correlation at
distance four of the five-term set. Fourier orthogonality separates its
zero-frequency contribution from the signed sum over other frequencies. -/

open Finset
open scoped BigOperators ComplexConjugate

section
/- Four bounded factors for the large-prime part suffice to pack an entire integer. -/

namespace NinePacking

private theorem split_product {x : ℕ} (hx : 0 < x) (Y : ℕ) :
    (x.primeFactorsList.filter (fun p => Y < 2*p^3)).prod *
      (x.primeFactorsList.filter (fun p => ¬ Y < 2*p^3)).prod = x := by
  simpa [Nat.prod_primeFactorsList hx.ne'] using
    List.prod_map_filter_mul_prod_map_filter_not (fun p : ℕ => Y < 2*p^3) id x.primeFactorsList

private theorem core_le {x : ℕ} (hx : 0 < x) (Y : ℕ) :
    (x.primeFactorsList.filter (fun p => Y < 2*p^3)).prod ≤ x :=
  Nat.le_of_dvd hx ⟨_, (split_product hx Y).symm⟩

private theorem core_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (Y : ℕ) :
    ((a*b).primeFactorsList.filter (fun p => Y < 2*p^3)).prod =
      (a.primeFactorsList.filter (fun p => Y < 2*p^3)).prod *
      (b.primeFactorsList.filter (fun p => Y < 2*p^3)).prod := by
  have perm := (Nat.perm_primeFactorsList_mul ha.ne' hb.ne').filter
    (fun p => decide (Y < 2*p^3))
  simpa [List.filter_append] using perm.prod_eq

private theorem place {Y q a b c d : ℕ} (hY : 0 < Y) (small : 2*q^3 ≤ Y)
    (bound : a*b*c*d*q ≤ 2*Y^3) :
    a*q ≤ Y ∨ b*q ≤ Y ∨ c*q ≤ Y ∨ d*q ≤ Y := by
  by_contra! h
  obtain ⟨ha, hb, hc, hd⟩ := h
  have hpow : Y^4 < (a*q)*(b*q)*(c*q)*(d*q) := by
    calc
      Y^4 = Y*Y*Y*Y := by ring
      _ < _ := by gcongr
  apply hpow.not_ge
  calc
    (a*q)*(b*q)*(c*q)*(d*q) = (a*b*c*d*q)*q^3 := by ring
    _ ≤ (2*Y^3)*q^3 := Nat.mul_le_mul_right _ bound
    _ = Y^3 * (2*q^3) := by ring
    _ ≤ Y^3 * Y := Nat.mul_le_mul_left _ small
    _ = Y^4 := by ring

private theorem fill {Y : ℕ} (hY : 0 < Y) (s : List ℕ) {a b c d : ℕ}
    (hsmall : ∀ q ∈ s, 0 < q ∧ 2*q^3 ≤ Y)
    (ha : a ≤ Y) (hb : b ≤ Y) (hc : c ≤ Y) (hd : d ≤ Y)
    (hi : a*b*c*d*s.prod ≤ 2*Y^3) :
    ∃ w x y z : ℕ, w ≤ Y ∧ x ≤ Y ∧ y ≤ Y ∧ z ≤ Y ∧
      w*x*y*z = a*b*c*d*s.prod := by
  induction s generalizing a b c d with
  | nil => exact ⟨a,b,c,d,ha,hb,hc,hd,by simp⟩
  | cons q s ih =>
    have hs : ∀ p ∈ s, 0 < p ∧ 2*p^3 ≤ Y :=
      fun p hp => hsmall p (List.mem_cons_of_mem _ hp)
    have hp : 0 < s.prod := List.prod_pos (fun p h => (hs p h).1)
    have he : a*b*c*d*(q::s).prod = (a*b*c*d*q)*s.prod := by
      simp [Nat.mul_assoc]
    rw [he] at hi ⊢
    have bound : a*b*c*d*q ≤ 2*Y^3 :=
      (Nat.le_mul_of_pos_right _ hp).trans hi
    obtain h | h | h | h := place hY (hsmall q (by simp)).2 bound
    · have eqn : a*b*c*d*q = (a*q)*b*c*d := by ring
      rw [eqn] at hi ⊢
      exact ih hs h hb hc hd hi
    · have eqn : a*b*c*d*q = a*(b*q)*c*d := by ring
      rw [eqn] at hi ⊢
      exact ih hs ha h hc hd hi
    · have eqn : a*b*c*d*q = a*b*(c*q)*d := by ring
      rw [eqn] at hi ⊢
      exact ih hs ha hb h hd hi
    · have eqn : a*b*c*d*q = a*b*c*(d*q) := by ring
      rw [eqn] at hi ⊢
      exact ih hs ha hb hc h hi

private theorem omit_minimum {Y x a b c d : ℕ} (hY : 16 ≤ Y) (lo : Y^3 ≤ x)
    (ha : a ≤ Y) (hb : b ≤ Y) (hc : c ≤ Y)
    (hda : d ≤ a) (hdb : d ≤ b) (hdc : d ≤ c) (eqn : x = a*b*c*d) :
    ∃ u v w : ℕ, u ≤ Y ∧ v ≤ Y ∧ w ≤ Y ∧ 2*Y^2 ≤ u*v*w ∧ u*v*w ∣ x := by
  refine ⟨a,b,c,ha,hb,hc,?_,⟨d,eqn⟩⟩
  have hd3 : d^3 ≤ a*b*c := by
    calc
      d^3 = d*d*d := by ring
      _ ≤ _ := by gcongr
  have hscale : (2*Y^2)^4 ≤ x^3 := by
    calc
      (2*Y^2)^4 = 16*Y^8 := by ring
      _ ≤ Y*Y^8 := Nat.mul_le_mul_right _ hY
      _ = (Y^3)^3 := by ring
      _ ≤ x^3 := Nat.pow_le_pow_left lo _
  have htop : x^3 ≤ (a*b*c)^4 := by
    calc
      x^3 = (a*b*c)^3*d^3 := by rw [eqn, mul_pow]
      _ ≤ (a*b*c)^3*(a*b*c) := Nat.mul_le_mul_left _ hd3
      _ = _ := by ring
  by_contra! h
  exact (Nat.pow_lt_pow_left h (by decide : 4 ≠ 0)).not_ge (hscale.trans htop)

private theorem four_to_cert {Y x a b c d : ℕ} (hY : 16 ≤ Y) (lo : Y^3 ≤ x)
    (ha : a ≤ Y) (hb : b ≤ Y) (hc : c ≤ Y) (hd : d ≤ Y) (eqn : a*b*c*d = x) :
    ∃ u v w : ℕ, u ≤ Y ∧ v ≤ Y ∧ w ≤ Y ∧ 2*Y^2 ≤ u*v*w ∧ u*v*w ∣ x := by
  have opts : (d ≤ a ∧ d ≤ b ∧ d ≤ c) ∨ (c ≤ a ∧ c ≤ b ∧ c ≤ d) ∨
      (b ≤ a ∧ b ≤ c ∧ b ≤ d) ∨ (a ≤ b ∧ a ≤ c ∧ a ≤ d) := by omega
  rcases opts with h | h | h | h
  · exact omit_minimum hY lo ha hb hc h.1 h.2.1 h.2.2 eqn.symm
  · exact omit_minimum hY lo ha hb hd h.1 h.2.1 h.2.2 (by rw [← eqn]; ring)
  · exact omit_minimum hY lo ha hc hd h.1 h.2.1 h.2.2 (by rw [← eqn]; ring)
  · exact omit_minimum hY lo hb hc hd h.1 h.2.1 h.2.2 (by rw [← eqn]; ring)

theorem certificate_iff {Y x : ℕ} (hY : 16 ≤ Y) (lo : Y^3 ≤ x) (hi : x ≤ 2*Y^3) :
    (∃ a b c : ℕ, a ≤ Y ∧ b ≤ Y ∧ c ≤ Y ∧ 2*Y^2 ≤ a*b*c ∧ a*b*c ∣ x) ↔
    ∃ a b c d : ℕ, a ≤ Y ∧ b ≤ Y ∧ c ≤ Y ∧ d ≤ Y ∧
      a*b*c*d = (x.primeFactorsList.filter (fun p => Y < 2*p^3)).prod := by
  have hYp : 0 < Y := by omega
  have hx : 0 < x := (pow_pos hYp 3).trans_le lo
  constructor
  · rintro ⟨a,b,c,ha,hb,hc,hs,d,he⟩
    subst x
    have ap : 0 < a := by by_contra! h; simp_all
    have bp : 0 < b := by by_contra! h; simp_all
    have cp : 0 < c := by by_contra! h; simp_all
    have dp : 0 < d := by by_contra! h; simp_all
    have hd : d ≤ Y := by
      have mul_bound : 2*Y^2*d ≤ 2*Y^2*Y := calc
        2*Y^2*d ≤ a*b*c*d := Nat.mul_le_mul_right _ hs
        _ ≤ 2*Y^2*Y := by convert hi using 1; ring
      exact Nat.le_of_mul_le_mul_left mul_bound (by positivity)
    refine ⟨_,_,_,_, (core_le ap Y).trans ha, (core_le bp Y).trans hb,
      (core_le cp Y).trans hc, (core_le dp Y).trans hd, ?_⟩
    rw [core_mul (by positivity) dp, core_mul (by positivity) cp, core_mul ap bp]
  · rintro ⟨a,b,c,d,ha,hb,hc,hd,he⟩
    let s := x.primeFactorsList.filter (fun p => ¬ Y < 2*p^3)
    have total : a*b*c*d*s.prod = x := by rw [he]; exact split_product hx Y
    have sm : ∀ p ∈ s, 0 < p ∧ 2*p^3 ≤ Y := by
      intro p hp
      simp only [s, List.mem_filter, decide_eq_true_eq] at hp
      exact ⟨(Nat.prime_of_mem_primeFactorsList hp.1).pos, Nat.le_of_not_gt hp.2⟩
    obtain ⟨w,u,v,z,hw,hu,hv,hz,eqn⟩ :=
      fill hYp s sm ha hb hc hd (total.trans_le hi)
    exact four_to_cert hY lo hw hu hv hz (eqn.trans total)

private theorem list_cube {Y : ℕ} (s : List ℕ) (hs : ∀ p ∈ s, Y < 2*p^3) :
    (Y+1)^s.length ≤ 2^s.length*s.prod^3 := by
  induction s with
  | nil => simp
  | cons q s ih =>
    have hq : Y+1 ≤ 2*q^3 := hs q (by simp)
    have ht := ih (fun p hp => hs p (List.mem_cons_of_mem _ hp))
    calc
      (Y+1)^(q::s).length = (Y+1)^s.length*(Y+1) := by simp [pow_succ]
      _ ≤ (2^s.length*s.prod^3)*(2*q^3) := Nat.mul_le_mul ht hq
      _ = _ := by simp only [List.length_cons, List.prod_cons, pow_succ]; ring

theorem large_length_le_nine {Y x : ℕ} (hY : 8192 ≤ Y) (hx : 0 < x)
    (hi : x ≤ 2*Y^3) :
    (x.primeFactorsList.filter (fun p => Y < 2*p^3)).length ≤ 9 := by
  let l := x.primeFactorsList.filter (fun p => Y < 2*p^3)
  change l.length ≤ 9
  by_contra! h
  have ht : (l.take 10).length = 10 := by
    rw [List.length_take, min_eq_left (by omega)]
  have hp := list_cube (Y := Y) (l.take 10) (by
    intro p hm
    have : p ∈ l := List.mem_of_mem_take hm
    simpa only [l, List.mem_filter, decide_eq_true_eq] using (List.mem_filter.mp this).2)
  rw [ht] at hp
  have hp0 : 0 < l.prod := List.prod_pos (by
    intro p hpm; exact (Nat.prime_of_mem_primeFactorsList (List.mem_filter.mp hpm).1).pos)
  have hdiv : (l.take 10).prod ∣ l.prod := ⟨_, (List.prod_take_mul_prod_drop l 10).symm⟩
  have part : (l.take 10).prod ≤ x := (Nat.le_of_dvd hp0 hdiv).trans (core_le hx Y)
  have final : Y^10 < 8192*Y^9 := calc
    Y^10 < (Y+1)^10 := Nat.pow_lt_pow_left (by omega) (by decide)
    _ ≤ 2^10*(l.take 10).prod^3 := hp
    _ ≤ 2^10*(2*Y^3)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (part.trans hi) _)
    _ = _ := by ring
  have cancel := Nat.mul_le_mul_right (Y^9) hY
  rw [show Y^10 = Y * Y^9 by ring] at final
  omega

end NinePacking
end

section
/- Assigning the occurrences of prime factors to bounded factors. -/

namespace NinePacking

open Finset

private theorem prepend_bin (L : List ℕ) (p t c : ℕ) (g : ℕ → ℕ) :
    (∏ i ∈ (range (p::L).length).filter (fun i => Nat.casesOn i t g = c), (p::L)[i]!) =
      (∏ i ∈ (range L.length).filter (fun i => g i = c), L[i]!) * (if t=c then p else 1) := by
  simp only [List.length_cons, prod_filter, prod_range_succ']
  simp

private theorem color_factors (L : List ℕ) (hp : ∀ p ∈ L, p.Prime) (v : ℕ → ℕ)
    (hv : (∏ c ∈ range 4, v c) = L.prod) :
    ∃ g : ℕ → ℕ, (∀ i < L.length, g i < 4) ∧
      ∀ c < 4, (∏ i ∈ (range L.length).filter (fun i => g i = c), L[i]!) = v c := by
  induction L generalizing v with
  | nil =>
    refine ⟨fun _ => 0, by simp, ?_⟩
    intro c hc
    have cdiv := Finset.dvd_prod_of_mem v (Finset.mem_range.mpr hc)
    rw [hv] at cdiv
    simpa using (Nat.eq_one_of_dvd_one cdiv).symm
  | cons p L ih =>
    have pp := hp p (by simp)
    have pd : p ∣ ∏ c ∈ range 4, v c := hv.symm ▸ (by simp)
    obtain ⟨t, ht, z, hz⟩ := (pp.prime.dvd_finsetProd_iff v).mp pd
    have same : (∏ c ∈ range 4, Function.update v t z c) = L.prod := by
      apply Nat.eq_of_mul_eq_mul_left pp.pos
      rw [prod_update_of_mem ht, sdiff_singleton_eq_erase, ← mul_assoc, ← hz,
        mul_prod_erase _ _ ht, hv, List.prod_cons]
    obtain ⟨g, hg, prod⟩ :=
      ih (fun u hu => hp u (List.mem_cons_of_mem _ hu)) (Function.update v t z) same
    refine ⟨fun i => Nat.casesOn i t g, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => exact mem_range.mp ht
      | succ i => exact hg i (by simpa using hi)
    · intro c hc
      rw [prepend_bin, prod c hc]
      by_cases h : t = c
      · subst c; simp [hz, mul_comm]
      · simp [h, Ne.symm h]

private theorem prod_indices (L : List ℕ) : (∏ i ∈ range L.length, L[i]!) = L.prod := by
  induction L with
  | nil => simp
  | cons p L ih =>
    calc
      _ = (∏ i ∈ range L.length, L[i]!) * p := by simp [prod_range_succ']
      _ = (p::L).prod := by rw [ih]; simp [mul_comm]

theorem packing_iff_coloring (L : List ℕ) (hp : ∀ p ∈ L, p.Prime) (Y : ℕ) :
    (∃ a b c d : ℕ, a ≤ Y ∧ b ≤ Y ∧ c ≤ Y ∧ d ≤ Y ∧ a*b*c*d = L.prod) ↔
    ∃ g : ℕ → ℕ, (∀ i < L.length, g i < 4) ∧
      ∀ c < 4, (∏ i ∈ (range L.length).filter (fun i => g i = c), L[i]!) ≤ Y := by
  constructor
  · rintro ⟨a,b,c,d,ha,hb,hc,hd,total⟩
    let v : ℕ → ℕ := fun i => if i=0 then a else if i=1 then b else if i=2 then c else d
    have hv : (∏ j ∈ range 4, v j) = L.prod := by
      simpa [v, prod_range_succ] using total
    obtain ⟨g,hg,eqn⟩ := color_factors L hp v hv
    refine ⟨g,hg,?_⟩
    intro j hj
    rw [eqn j hj]
    simp only [v]; split_ifs <;> assumption
  · rintro ⟨g, hg, hb⟩
    let v : ℕ → ℕ := fun j => ∏ i ∈ (range L.length).filter (fun i => g i = j), L[i]!
    have total : (∏ j ∈ range 4, v j) = L.prod := by
      exact (prod_fiberwise_of_maps_to (fun i hi => mem_range.mpr (hg i (mem_range.mp hi)))
        (fun i => L[i]!)).trans (prod_indices L)
    exact ⟨v 0,v 1,v 2,v 3, hb 0 (by decide),hb 1 (by decide),hb 2 (by decide),
      hb 3 (by decide), by simpa [prod_range_succ] using total⟩

end NinePacking
end

section
/- Sharp pairing conditions for the large prime occurrences in a four-factor box. -/

open Finset
namespace NineWeightedMatch

private theorem subproduct {s : ℕ} {q : ℕ → ℕ} (pos : ∀ i<s, 1 ≤ q i)
    {A B : Finset ℕ} (sub : A⊆B) (small : B⊆range s) :
    ∏i∈A, q i  ≤  ∏i∈B, q i := by
  exact Finset.prod_le_prod_of_subset_of_one_le sub (fun _ _ => Nat.zero_le _)
    (fun i hi _ => pos i (mem_range.mp (small hi)))

private theorem necessary {s Y : ℕ} (q : ℕ → ℕ) (pos : ∀ i<s, 1 ≤ q i)
    (mono : ∀ i<s, ∀j<s, i ≤ j → q i ≤ q j) (large : ∀i<s, Y<(q i)^3)
    (g : ℕ → ℕ) (col : ∀i<s, g i<4)
    (bins : ∀c<4, ∏i∈(range s).filter (fun i=>g i=c), q i  ≤  Y) :
    s ≤ 8 ∧ (∀i<s, q i ≤ Y) ∧ ∀j<s-4, q j*q (2*(s-4)-1-j) ≤ Y := by
  classical
  let F := fun l c : ℕ => (Ico l s).filter (fun i=>g i=c)
  have mem {l c i} : i∈F l c ↔ l ≤ i ∧ i<s ∧ g i=c := by
    simp [F,and_assoc]
  have fzero (c : ℕ) : F 0 c=(range s).filter (fun i=>g i=c) := by
    ext i; simp [F]
  have ins (l c : ℕ) : F l c⊆F 0 c := fun i h => mem.mpr ⟨Nat.zero_le _,(mem.mp h).2⟩
  have inside (l c : ℕ) : F l c⊆range s := fun i h => mem_range.mpr (mem.mp h).2.1
  have limit (c : ℕ) (hc:c<4) : ∏i∈F 0 c, q i  ≤  Y := fzero c ▸ bins c hc
  have cardSum (l : ℕ) : ∑c∈range 4, (F l c).card = s-l := by
    have h := Finset.card_eq_sum_card_fiberwise (f:=g) (s:=Ico l s) (t:=range 4)
      (fun x hx=>mem_range.mpr (col x (mem_Ico.mp hx).2))
    simpa [F] using h.symm
  have cap (c : ℕ) (hc:c<4) : (F 0 c).card ≤ 2 := by
    by_contra! bad
    have hs : 0<s := by
      obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0<(F 0 c).card)
      exact (Nat.zero_le i).trans_lt (mem.mp hi).2.1
    have lb := Finset.prod_le_prod (s:=F 0 c) (f:=fun _=>q 0) (g:=q)
      (fun _ _ => Nat.zero_le _) (fun i hi=>mono 0 hs i (mem.mp hi).2.1 (Nat.zero_le i))
    rw [Finset.prod_const] at lb
    have power : q 0^3  ≤  q 0^(F 0 c).card := Nat.pow_le_pow_right (pos 0 hs) (by omega)
    exact (not_lt_of_ge (power.trans (lb.trans (limit c hc)))) (large 0 hs)
  have total : s ≤ 8 := by
    have h := Finset.sum_le_sum (s:=range 4) (g:=fun _=>2) (fun c hc=>cap c (mem_range.mp hc))
    rw [cardSum] at h
    simpa using h
  have one (i : ℕ) (hi:i<s) : q i ≤ Y := by
    have sub : ({i} : Finset ℕ) ⊆ F 0 (g i) := singleton_subset_iff.mpr (mem.mpr ⟨Nat.zero_le _,hi,rfl⟩)
    simpa using (subproduct pos sub (inside 0 (g i))).trans (limit (g i) (col i hi))
  refine ⟨total,one,?_⟩
  intro j hj
  let u := 2*(s-4)-1-j
  have ju : j ≤ u := by dsimp [u]; omega
  have us : u<s := by dsimp [u]; omega
  by_contra! wrong
  change Y<q j*q u at wrong
  have per (c : ℕ) (hc:c<4) : (F j c).card + (F u c).card  ≤  2 := by
    by_cases hu : (F u c).Nonempty
    · obtain ⟨k,hk⟩ := hu
      have uniq (i : ℕ) (hi:i∈F j c) : i=k := by
        by_contra fail
        have sub : ({i,k}:Finset ℕ) ⊆ F 0 c := by
          refine insert_subset_iff.mpr ⟨ins j c hi,singleton_subset_iff.mpr (ins u c hk)⟩
        have pair := (subproduct pos sub (inside 0 c)).trans (limit c hc)
        simp only [Finset.prod_insert (show i∉({k}:Finset ℕ) by simpa using fail),Finset.prod_singleton] at pair
        have q0 := mono j (by omega) i (mem.mp hi).2.1 (mem.mp hi).1
        have q1 := mono u us k (mem.mp hk).2.1 (mem.mp hk).1
        exact (not_lt_of_ge ((Nat.mul_le_mul q0 q1).trans pair)) wrong
      have sj : F j c ⊆ {k} := fun i hi=>mem_singleton.mpr (uniq i hi)
      have su : F u c ⊆ {k} := fun i hi=>sj (mem.mpr ⟨ju.trans (mem.mp hi).1,(mem.mp hi).2⟩)
      have a := card_le_card sj; have b := card_le_card su
      simp only [card_singleton] at a b
      omega
    · have eq := Finset.not_nonempty_iff_eq_empty.mp hu
      rw [eq,card_empty,Nat.add_zero]
      exact (card_le_card (ins j c)).trans (cap c hc)
  have less := Finset.sum_le_sum (s:=range 4) (g:=fun _=>2) (fun c hc=>per c (mem_range.mp hc))
  rw [Finset.sum_add_distrib,cardSum,cardSum] at less
  norm_num at less
  dsimp [u] at less
  omega

private theorem sufficient {s Y : ℕ} (q : ℕ → ℕ) (y : 1 ≤ Y)
    (size : s ≤ 8) (single : ∀i<s, q i ≤ Y)
    (pairs : ∀j<s-4, q j*q (2*(s-4)-1-j) ≤ Y) :
    ∃g : ℕ→ℕ, (∀i<s, g i<4) ∧ ∀c<4, ∏i∈(range s).filter (fun i=>g i=c), q i  ≤  Y := by
  classical
  let t := s-4
  let g := fun i : ℕ => if i<t then i else if i<2*t then 2*t-1-i else i-t
  have ts : 2*t ≤ s := by dsimp [t]; omega
  refine ⟨g,?_,?_⟩
  · intro i hi
    dsimp [g,t]
    split_ifs <;> omega
  · intro c hc
    by_cases ct : c<t
    · have eq : (range s).filter (fun i=>g i=c) = {c,2*t-1-c} := by
        ext i
        simp only [mem_filter,mem_range,mem_insert,mem_singleton]
        dsimp [g]
        split_ifs <;> omega
      have neq : c≠2*t-1-c := by omega
      rw [eq,prod_insert (by simpa using neq),prod_singleton]
      exact pairs c ct
    · by_cases active : c+t<s
      · have eq : (range s).filter (fun i=>g i=c) = {c+t} := by
          ext i
          simp only [mem_filter,mem_range,mem_singleton]
          dsimp [g]
          split_ifs <;> omega
        rw [eq,prod_singleton]
        exact single _ active
      · have eq : (range s).filter (fun i=>g i=c) = ∅ := by
          ext i
          simp only [mem_filter,mem_range,notMem_empty,iff_false]
          dsimp [g]
          split_ifs <;> omega
        simpa [eq] using y

/-- Matching the first twice the number of required pairs gives the four-bin criterion. -/
theorem sorted_packing {s Y : ℕ} (q : ℕ → ℕ) (y : 1 ≤ Y) (pos : ∀i<s, 1 ≤ q i)
    (mono : ∀i<s, ∀j<s, i ≤ j → q i ≤ q j) (large : ∀i<s, Y<(q i)^3) :
    (∃g : ℕ→ℕ, (∀i<s, g i<4) ∧ ∀c<4, ∏i∈(range s).filter (fun i=>g i=c), q i  ≤  Y) ↔
      s ≤ 8 ∧ (∀i<s, q i ≤ Y) ∧ ∀j<s-4, q j*q (2*(s-4)-1-j) ≤ Y := by
  constructor
  · rintro ⟨g,hg,hprod⟩
    exact necessary q pos mono large g hg hprod
  · rintro ⟨hs,one,two⟩
    exact sufficient q y hs one two

/-- The criterion in sorted-list form, with repeated occurrences retained. -/
theorem list_packing (L : List ℕ) {Y : ℕ} (y : 1 ≤ Y) (sorted : L.Pairwise (· ≤ ·))
    (pos : ∀ p ∈ L, 1 ≤ p) (large : ∀ p ∈ L, Y < p ^ 3) :
    (∃ g : ℕ → ℕ, (∀ i < L.length, g i < 4) ∧ ∀ c < 4,
      ∏ i ∈ (range L.length).filter (fun i => g i = c), L[i]! ≤ Y) ↔
      L.length ≤ 8 ∧ (∀ i < L.length, L[i]! ≤ Y) ∧
        ∀ j < L.length-4, L[j]! * L[2*(L.length-4)-1-j]! ≤ Y := by
  apply sorted_packing (fun i => L[i]!) y
  · intro i hi
    rw [getElem!_pos L i hi]
    exact pos _ (List.getElem_mem hi)
  · intro i hi j hj hij
    rw [getElem!_pos L i hi,getElem!_pos L j hj]
    rcases eq_or_lt_of_le hij with rfl | h
    · rfl
    · exact List.pairwise_iff_getElem.mp sorted i j hi hj h
  · intro i hi
    rw [getElem!_pos L i hi]
    exact large _ (List.getElem_mem hi)

end NineWeightedMatch
end

section
/- Prime divisors in a fixed-ratio shell around the cube root of the scale. -/

namespace NineSmallRare

open Finset Filter
open scoped Classical

private theorem prime_budget (K : ℕ) : ∀ᶠ t : ℕ in atTop,
    K * t.primeCounting ≤ t := by
  have hc := tendsto_natCast_atTop_atTop.eventually
    (Chebyshev.eventually_primeCounting_le (ε := 1) zero_lt_one)
  have hlog := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop
      ((K : ℝ) * (Real.log 4 + 1))
  filter_upwards [hc, hlog, eventually_gt_atTop 1] with t hπ hℓ ht
  simp only [Function.comp_apply, Nat.floor_natCast] at hπ hℓ
  have hl : 0 < Real.log (t : ℝ) := Real.log_pos (by exact_mod_cast ht)
  have hleft := mul_le_mul_of_nonneg_left ((le_div_iff₀ hl).mp hπ)
    (Nat.cast_nonneg (α := ℝ) K)
  have hright := mul_le_mul_of_nonneg_right hℓ (Nat.cast_nonneg (α := ℝ) t)
  have h : (K : ℝ) * (t.primeCounting : ℝ) ≤ t := by
    apply (mul_le_mul_iff_left₀ hl).mp
    linarith only [hleft, hright]
  exact_mod_cast h

/-- A fixed prime factor in the cube-root shell costs zero density, uniformly in
the nine translated positions. The threshold covers both sides of `p³ = Y`. -/
theorem rare_window (K : ℕ) : ∃ Z : ℕ, ∀ Y ≥ Z,
    K * ((Icc (Y^3+9) (2*Y^3-9)).filter (fun m => ∃ i < 9, ∃ p : ℕ,
      p.Prime ∧ p ∣ m-i ∧ Y < 2*p^3 ∧ p^3 ≤ 2*Y)).card ≤ Y^3 := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp (prime_budget (72*K))
  refine ⟨2*M^3, fun Y hY => ?_⟩
  by_cases h : ∃ t : ℕ, t.Prime ∧ Y < 2*t^3 ∧ t^3 ≤ 2*Y
  · obtain ⟨t, ht, htlo, hthi⟩ := h
    have tpos := ht.pos
    have hMt : M ≤ t := by
      by_contra! h
      have hpow := Nat.pow_le_pow_left h.le 3
      omega
    have hpi := hM (2*t) (by omega)
    have cost : 36*K*(2*t).primeCounting ≤ t := by nlinarith only [hpi]
    let rows := ((range 9) ×ˢ (2*t).primesLE) ×ˢ Icc 1 (4*Y^3/t)
    let emit := fun z : (ℕ × ℕ) × ℕ => z.1.1 + z.1.2*z.2
    have hrows : ((Icc (Y^3+9) (2*Y^3-9)).filter (fun m => ∃ i < 9, ∃ p : ℕ,
        p.Prime ∧ p ∣ m-i ∧ Y < 2*p^3 ∧ p^3 ≤ 2*Y)) ⊆ rows.image emit := by
      intro m hm
      obtain ⟨hb,i,hi,p,hp,hdiv,plo,phi⟩ := mem_filter.mp hm
      obtain ⟨mlo,mhi⟩ := mem_Icc.mp hb
      have pup : p ≤ 2*t := by
        by_contra! hh
        have hpow := Nat.pow_le_pow_left hh.le 3
        nlinarith only [hpow, htlo, phi]
      have tup : t ≤ 2*p := by
        by_contra! hh
        have hpow := Nat.pow_le_pow_left hh.le 3
        nlinarith only [hpow, plo, hthi]
      obtain ⟨q, hq⟩ := hdiv
      have qpos : 1 ≤ q := by
        by_contra! hq0
        have eq := Nat.eq_zero_of_le_zero (by omega : q ≤ 0)
        simp [eq] at hq
        omega
      have qle : q ≤ 4*Y^3/t := by
        apply (Nat.le_div_iff_mul_le tpos).mpr
        have hmul := Nat.mul_le_mul_left q tup
        have hmle : m ≤ 2*Y^3 := mhi.trans (Nat.sub_le _ _)
        have hsub : m-i ≤ 2*Y^3 := (Nat.sub_le _ _).trans hmle
        rw [hq] at hsub
        nlinarith only [hmul, hsub]
      exact mem_image.mpr ⟨((i,p),q),mem_product.mpr
        ⟨mem_product.mpr ⟨mem_range.mpr hi,Nat.mem_primesLE.mpr ⟨pup,hp⟩⟩,
          mem_Icc.mpr ⟨qpos,qle⟩⟩,by dsimp [emit]; omega⟩
    have cnt := (card_le_card hrows).trans card_image_le
    have size : rows.card = 9*(2*t).primeCounting*(4*Y^3/t) := by
      simp [rows, Nat.card_Icc]
    rw [size] at cnt
    have hh := Nat.mul_le_mul_left K cnt
    have hc := Nat.mul_le_mul_right (4*Y^3/t) cost
    have hdiv := Nat.mul_div_le (4*Y^3) t
    nlinarith only [hh,hc,hdiv]
  · have hh : ((Icc (Y^3+9) (2*Y^3-9)).filter (fun m => ∃ i < 9, ∃ p : ℕ,
        p.Prime ∧ p ∣ m-i ∧ Y < 2*p^3 ∧ p^3 ≤ 2*Y)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro m hm
      obtain ⟨_,_,_,p,hp,_,hlo,hhi⟩ := mem_filter.mp hm
      exact h ⟨p,hp,hlo,hhi⟩
    simp [hh]

theorem shell_window (K : ℕ) : ∃ Z : ℕ, ∀ Y ≥ Z,
    K * ((Icc (Y^3+9) (2*Y^3-9)).filter (fun m => ∃ i < 9, ∃ p : ℕ,
      p.Prime ∧ p ∣ m-i ∧ Y < 2*p^3 ∧ p^3 ≤ Y)).card ≤ Y^3 := by
  obtain ⟨Z,hZ⟩ := rare_window K
  refine ⟨Z,fun Y hY => le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) (hZ Y hY)⟩
  intro m hm
  obtain ⟨hb,i,hi,p,hp,hdiv,hlo,hhi⟩ := mem_filter.mp hm
  exact mem_filter.mpr ⟨hb,i,hi,p,hp,hdiv,hlo,by omega⟩

end NineSmallRare
end

section
open Finset
open scoped BigOperators ComplexConjugate

namespace NineFourier

private theorem character_sum {M : ℕ} [NeZero M] (t : ZMod M) :
    ∑ k : ZMod M, ZMod.stdAddChar (t*k) = if t=0 then (M : ℂ) else 0 := by
  classical
  by_cases ht : t=0
  · simp [ht]
  · rw [if_neg ht]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar M ht)

private theorem character_difference {M : ℕ} [NeZero M] (x y h k : ZMod M) :
    ZMod.stdAddChar (-(h*k)) * ZMod.stdAddChar (x*k) *
      ZMod.stdAddChar (-(y*k)) = ZMod.stdAddChar ((x-y-h)*k) := by
  rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 1
  ring

private theorem expand_terms (A : Finset ℕ) (P : ℂ) (F G : ℕ → ℂ) (C : ℕ → ℕ → ℂ)
    (term : ∀ x y, P * F x * G y = C x y) :
    P * (∑ x ∈ A, F x) * (∑ y ∈ A, G y) = ∑ x ∈ A, ∑ y ∈ A, C x y := by
  rw [Finset.mul_sum A F P, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => term x y

private theorem frequency_terms {M : ℕ} [NeZero M] (A : Finset ℕ) (h k : ZMod M) :
    ZMod.stdAddChar (-(h*k)) * (∑ x ∈ A, ZMod.stdAddChar ((x : ZMod M)*k)) *
       (∑ y ∈ A, ZMod.stdAddChar (-((y : ZMod M)*k))) =
    ∑ x ∈ A, ∑ y ∈ A, ZMod.stdAddChar (((x : ZMod M)-(y : ZMod M)-(h : ZMod M))*k) :=
  expand_terms A (ZMod.stdAddChar (-(h*k)))
    (fun x : ℕ => ZMod.stdAddChar ((x : ZMod M)*k))
    (fun y : ℕ => ZMod.stdAddChar (-((y : ZMod M)*k)))
    (fun x y : ℕ => ZMod.stdAddChar (((x : ZMod M)-(y : ZMod M)-h)*k))
    (fun x y : ℕ => character_difference (M := M) (x : ZMod M) (y : ZMod M) h k)

private theorem negative_character {M : ℕ} [NeZero M] (x : ZMod M) :
    ZMod.stdAddChar (-x) = conj (ZMod.stdAddChar x) := by
  change ((ZMod.toCircle (-x) : Circle) : ℂ) = conj ((ZMod.toCircle x : Circle) : ℂ)
  rw [AddChar.map_neg_eq_inv]
  exact Circle.coe_inv_eq_conj _

theorem spectrum {M : ℕ} [NeZero M] (A : Finset ℕ) (h : ℕ)
    (rangeA : ∀ a∈A, h≤a ∧ a+h<M) :
    (M : ℝ) * ((A.filter (fun x => x-h ∈ A)).card : ℝ) =
    (A.card : ℝ)^2 + (∑ k ∈ (Finset.univ : Finset (ZMod M)).erase 0,
      ZMod.stdAddChar (-((h : ZMod M)*k)) *
        (Complex.normSq (∑ x ∈ A, ZMod.stdAddChar ((x : ZMod M)*k)) : ℂ)).re := by
  classical
  let w (k : ZMod M) : ℂ := ZMod.stdAddChar (-((h : ZMod M)*k)) *
    (Complex.normSq (∑ x ∈ A, ZMod.stdAddChar ((x : ZMod M)*k)) : ℂ)
  have row (k : ZMod M) : w k = ∑ x ∈ A, ∑ y ∈ A,
      ZMod.stdAddChar (((x : ZMod M)-(y : ZMod M)-(h : ZMod M))*k) := by
    dsimp only [w]
    rw [Complex.normSq_eq_conj_mul_self]
    simp only [map_sum]
    simp_rw [←negative_character]
    rw [mul_comm (∑ _ ∈ A, _), ← mul_assoc]
    apply frequency_terms
  have hv (x y : ℕ) (hx : x∈A) (hy : y∈A) :
      (x : ZMod M) - (y : ZMod M) - (h : ZMod M) = 0 ↔ y=x-h := by
    have xlo := (rangeA x hx).1
    have xhi := (rangeA x hx).2
    have yhi := (rangeA y hy).2
    constructor
    · intro eq
      have modEq : (x : ZMod M) = ((y+h : ℕ) : ZMod M) := by
        push_cast; linear_combination eq
      have eqn := ((ZMod.natCast_eq_natCast_iff _ _ _).mp modEq).eq_of_lt_of_lt (by omega) yhi
      omega
    · intro eq
      have e : x = y+h := by omega
      rw [e, Nat.cast_add]
      abel
  have total : (∑ k, w k) = (M : ℂ) * ((A.filter (fun x => x-h ∈ A)).card : ℂ) := by
    simp_rw [row]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (ZMod M))) (t := A)]
    simp_rw [character_sum]
    trans ∑ x ∈ A, ∑ y ∈ A, if y=x-h then (M : ℂ) else 0
    · exact Finset.sum_congr rfl (fun x hx => Finset.sum_congr rfl (fun y hy => by simp only [hv x y hx hy]))
    · simp only [Finset.sum_ite_eq', ← Finset.sum_filter]
      simp [mul_comm]
  have w0 : w 0 = (A.card : ℂ)^2 := by
    simp [w, Complex.normSq_eq_conj_mul_self, pow_two]
  have split := Finset.sum_erase_add (Finset.univ : Finset (ZMod M)) w (Finset.mem_univ 0)
  rw [total,w0] at split
  have re := congrArg Complex.re split
  have card_re : ((A.card : ℂ)^2).re = (A.card : ℝ)^2 := by
    simp [pow_two, Complex.mul_re]
  rw [Complex.add_re, card_re] at re
  simpa only [w, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul,
    sub_zero, add_comm] using re.symm

end NineFourier
end

section
open Finset
open scoped BigOperators Classical

namespace NineWindows

theorem lag_four (Y : ℕ) (P : ℕ → Prop) :
    let A := (Icc (Y^3+5) (2*Y^3-9)).filter (fun m => ∀ i<5, P (m-i))
    A.filter (fun m => m-4∈A) =
      (Icc (Y^3+9) (2*Y^3-9)).filter (fun m => ∀ i<9, P (m-i)) := by
  classical
  dsimp only
  ext m
  simp only [mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨⟨hl,hu⟩,left⟩,⟨⟨hl',_⟩,right⟩⟩
    refine ⟨⟨by omega,hu⟩,fun i hi => ?_⟩
    by_cases h : i<5
    · exact left i h
    · have t := right (i-4) (by omega)
      rwa [show m-4-(i-4)=m-i by omega] at t
  · rintro ⟨⟨hl,hu⟩,all⟩
    refine ⟨⟨⟨by omega,hu⟩,fun i hi => all i (by omega)⟩,⟨⟨by omega,by omega⟩,fun i hi => ?_⟩⟩
    have t := all (i+4) (by omega)
    rwa [show m-(i+4)=m-4-i by omega] at t

theorem bounds (Y : ℕ) (C G S : ℕ → Prop)
    (row : ∀ x, Y^3≤x → x≤2*Y^3 → (G x ↔ C x ∧ ¬S x)) :
    let I := Icc (Y^3+9) (2*Y^3-9)
    let full := I.filter fun m => ∀ i<9, C (m-i)
    let clean := I.filter fun m => ∀ i<9, G (m-i)
    let bad := I.filter fun m => ∃ i<9, S (m-i)
    clean.card≤full.card ∧ full.card≤clean.card+bad.card := by
  classical
  dsimp only
  constructor
  · apply card_le_card
    intro m hm
    simp only [mem_filter,mem_Icc] at hm ⊢
    obtain ⟨⟨lo,hi⟩,ok⟩ := hm
    exact ⟨⟨lo,hi⟩, fun i h => ((row (m-i) (by omega) (by omega)).mp (ok i h)).1⟩
  · refine (card_le_card (t := _ ∪ _) ?_).trans (card_union_le _ _)
    intro m hm
    simp only [mem_union,mem_filter,mem_Icc] at hm ⊢
    obtain ⟨⟨lo,hi⟩,ok⟩ := hm
    by_cases h : ∃ i<9, S (m-i)
    · exact Or.inr ⟨⟨lo,hi⟩,h⟩
    · exact Or.inl ⟨⟨lo,hi⟩,fun i hi' => (row (m-i) (by omega) (by omega)).mpr
        ⟨ok i hi', fun hs => h ⟨i,hi',hs⟩⟩⟩

end NineWindows
end

section
namespace NineDensity

theorem equivalence (f a b e : ℕ → ℕ) (v : ℕ → ℝ)
    (counts : ∀ Y, 16 ≤ Y → b Y ≤ f Y ∧ f Y ≤ b Y+e Y ∧ b Y ≤ a Y ∧ a Y ≤ 2*Y^3)
    (rare : ∀ K, ∃ Z, ∀ Y ≥ Z, K*e Y ≤ Y^3)
    (spectrum : ∀ Y, 16 ≤ Y →
      ((4*Y^3+1 : ℕ) : ℝ) * (b Y : ℝ) = (a Y : ℝ)^2 + v Y) :
    (∃ C : ℕ, ∀ J, ∃ Y ≥ J, 2≤Y ∧ Y^3 < C*f Y) ↔
    (∃ D : ℕ, 0<D ∧ ∀ J, ∃ Y ≥ J, 16≤Y ∧ Y^3 < D*a Y) ∧
    (∃ c : ℕ, 0<c ∧ ∀ D : ℕ, 0<D →
      (∀ J : ℕ, ∃ Y ≥ J, 16≤Y ∧ Y^3 < D*a Y) →
      ∀ J : ℕ, ∃ Y ≥ J, 16≤Y ∧ Y^3 < c*D*a Y ∧
        (a Y : ℝ)^2 ≤ (c : ℝ)*((a Y : ℝ)^2+v Y)) := by
  constructor
  · rintro ⟨C,full⟩
    have hC : 0<C := by
      obtain ⟨Y,_,_,hy⟩ := full 0
      by_contra! h
      simp [show C=0 by omega] at hy
    have thin (J : ℕ) : ∃ Y ≥ J, 16≤Y ∧ Y^3 < (2*C)*b Y := by
      obtain ⟨Z,hZ⟩ := rare (2*C)
      obtain ⟨Y,hY,_,hy⟩ := full (max (max J Z) 16)
      have y16 : 16≤Y := le_trans (le_max_right _ _) hY
      have hyz : Z≤Y := le_trans (le_max_right J Z) ((le_max_left _ _).trans hY)
      have t := hy.trans_le (Nat.mul_le_mul_left C (counts Y y16).2.1)
      have u := hZ Y hyz
      refine ⟨Y,(le_max_left J Z).trans ((le_max_left _ _).trans hY),y16,?_⟩
      rw [Nat.mul_add] at t
      rw [Nat.mul_assoc] at u ⊢
      omega
    constructor
    · refine ⟨2*C,by positivity,fun J => ?_⟩
      obtain ⟨Y,hJ,hw,hy⟩ := thin J
      exact ⟨Y,hJ,hw,hy.trans_le (Nat.mul_le_mul_left _ (counts Y hw).2.2.1)⟩
    · refine ⟨2*C,by positivity,fun D hD _ J => ?_⟩
      obtain ⟨Y,hJ,hw,hy⟩ := thin J
      obtain ⟨_,_,hba,hay⟩ := counts Y hw
      have scale : 2*C ≤ 2*C*D := by simpa using Nat.mul_le_mul_left (2*C) hD
      refine ⟨Y,hJ,hw,hy.trans_le (Nat.mul_le_mul scale hba),?_⟩
      rw [← spectrum Y hw]
      have mass : (a Y)^2 ≤ (2*C) * ((4*Y^3+1)*b Y) := calc
        _ ≤ (2*Y^3)^2 := Nat.pow_le_pow_left hay 2
        _ = (4*Y^3)*Y^3 := by ring
        _ ≤ (4*Y^3+1)*((2*C)*b Y) := Nat.mul_le_mul (by omega) hy.le
        _ = _ := by ring
      exact_mod_cast mass
  · rintro ⟨⟨D,hD,dense⟩,⟨c,hc,control⟩⟩
    refine ⟨5*(c*D)^2*c,fun J => ?_⟩
    obtain ⟨Y,hJ,hw,hy,hs⟩ := control D hD dense J
    obtain ⟨hbf,_,_,_⟩ := counts Y hw
    have pos : 0 < Y^3 := by positivity
    rw [← spectrum Y hw] at hs
    have hmass : (a Y)^2 ≤ c*((4*Y^3+1)*b Y) := by exact_mod_cast hs
    have hsq : Y^3*Y^3 < Y^3*(5*(c*D)^2*c*f Y) := calc
      _ < ((c*D)*a Y)*((c*D)*a Y) := Nat.mul_self_lt_mul_self hy
      _ = (c*D)^2*(a Y)^2 := by ring
      _ ≤ (c*D)^2*(c*((4*Y^3+1)*b Y)) := Nat.mul_le_mul_left _ hmass
      _ ≤ (c*D)^2*(c*((5*Y^3)*f Y)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) hbf))
      _ = _ := by ring
    exact ⟨Y,hJ,by omega,Nat.lt_of_mul_lt_mul_left hsq⟩

end NineDensity
end

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R2_H1_R1

open scoped Classical

/-- Positive density on unbounded scales for the explicit five-row test. -/
def H1 : Prop := by
  classical
  let fit (Y x : ℕ) : Prop :=
    let L := x.primeFactorsList.filter (fun p => Y < 2*p^3)
    (∀ p ∈ L, Y < p^3) ∧ L.length ≤ 8 ∧ (∀ i < L.length, L[i]! ≤ Y) ∧
      (∀ j < L.length-4, L[j]! * L[2*(L.length-4)-1-j]! ≤ Y)
  let A (Y : ℕ) := (Icc (Y^3+5) (2*Y^3-9)).filter (fun m => ∀ i<5, fit Y (m-i))
  exact ∃ D : ℕ, 0<D ∧ ∀ J : ℕ, ∃ Y ≥ J, 16≤Y ∧ Y^3 < D*(A Y).card

/-- On dense scales, the nonconstant Fourier modes leave a fixed fraction
of the zero-frequency term at translation four. -/
def H2 : Prop := by
  classical
  let fit (Y x : ℕ) : Prop :=
    let L := x.primeFactorsList.filter (fun p => Y < 2*p^3)
    (∀ p ∈ L, Y < p^3) ∧ L.length ≤ 8 ∧ (∀ i < L.length, L[i]! ≤ Y) ∧
      (∀ j < L.length-4, L[j]! * L[2*(L.length-4)-1-j]! ≤ Y)
  let A (Y : ℕ) := (Icc (Y^3+5) (2*Y^3-9)).filter (fun m => ∀ i<5, fit Y (m-i))
  let V (Y : ℕ) : ℝ := (∑ k ∈ (Finset.univ : Finset (ZMod (4*Y^3+1))).erase 0,
    ZMod.stdAddChar (-(4*k)) * (Complex.normSq (∑ m ∈ A Y,
      ZMod.stdAddChar ((m : ZMod (4*Y^3+1))*k)) : ℂ)).re
  exact ∃ c : ℕ, 0<c ∧ ∀ D : ℕ, 0<D →
    (∀ J : ℕ, ∃ Y ≥ J, 16≤Y ∧ Y^3 < D*(A Y).card) →
    ∀ J : ℕ, ∃ Y ≥ J, 16≤Y ∧ Y^3 < c*D*(A Y).card ∧
      ((A Y).card : ℝ)^2 ≤ (c : ℝ) * (((A Y).card : ℝ)^2 + V Y)

theorem clean_row {Y x : ℕ} (hY : 16≤Y) (lo : Y^3≤x) (hi : x≤2*Y^3) :
  let fit (Y x : ℕ) : Prop :=
    let L := x.primeFactorsList.filter (fun p => Y < 2*p^3)
    (∀ p ∈ L, Y < p^3) ∧ L.length ≤ 8 ∧ (∀ i < L.length, L[i]! ≤ Y) ∧
      (∀ j < L.length-4, L[j]! * L[2*(L.length-4)-1-j]! ≤ Y)
  let cert (Y x : ℕ) : Prop := ∃ a b c : ℕ, a≤Y ∧ b≤Y ∧ c≤Y ∧
    2*Y^2≤a*b*c ∧ a*b*c∣x
  let shell (Y x : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ p∣x ∧ Y<2*p^3 ∧ p^3≤Y
  fit Y x ↔ cert Y x ∧ ¬shell Y x := by
  classical
  let L := x.primeFactorsList.filter (fun p => Y<2*p^3)
  have hx : x≠0 := ne_of_gt ((pow_pos (show 0<Y by omega) 3).trans_le lo)
  have pm (p : ℕ) : p∈L ↔ p.Prime ∧ p∣x ∧ Y<2*p^3 := by
    simp only [L,List.mem_filter,decide_eq_true_eq,Nat.mem_primeFactorsList hx,and_assoc]
  have prime : ∀ p∈L,p.Prime := fun p hp => ((pm p).mp hp).1
  have sorted : L.Pairwise (· ≤ ·) := (Nat.primeFactorsList_sorted x).pairwise.filter _
  have outside : (∀ p∈L, Y<p^3) ↔
      ¬(∃ p : ℕ, p.Prime ∧ p∣x ∧ Y<2*p^3 ∧ p^3≤Y) := by
    constructor
    · rintro h ⟨p,hp,hd,hlo,hhi⟩
      exact (not_lt_of_ge hhi) (h p ((pm p).mpr ⟨hp,hd,hlo⟩))
    · intro h p hp
      by_contra! h'
      obtain ⟨pr,dv,cut⟩ := (pm p).mp hp
      exact h ⟨p,pr,dv,cut,h'⟩
  have base := (NinePacking.certificate_iff hY lo hi).trans
    (NinePacking.packing_iff_coloring L prime Y)
  constructor
  · rintro ⟨large,test⟩
    have matching := NineWeightedMatch.list_packing L (Y := Y) (by omega) sorted
      (fun p hp => (prime p hp).one_le) large
    exact ⟨base.mpr (matching.mpr test),outside.mp large⟩
  · rintro ⟨hcert,hs⟩
    have large := outside.mpr hs
    have matching := NineWeightedMatch.list_packing L (Y := Y) (by omega) sorted
      (fun p hp => (prime p hp).one_le) large
    exact ⟨large,matching.mp (base.mp hcert)⟩

theorem characterization : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R2.H1 ↔ H1 ∧ H2 := by
  classical
  let fit (Y x : ℕ) : Prop :=
    let L := x.primeFactorsList.filter (fun p => Y < 2*p^3)
    (∀ p ∈ L, Y < p^3) ∧ L.length ≤ 8 ∧ (∀ i < L.length, L[i]! ≤ Y) ∧
      (∀ j < L.length-4, L[j]! * L[2*(L.length-4)-1-j]! ≤ Y)
  let A (Y : ℕ) := (Icc (Y^3+5) (2*Y^3-9)).filter (fun m => ∀ i<5, fit Y (m-i))
  let V (Y : ℕ) : ℝ := (∑ k ∈ (Finset.univ : Finset (ZMod (4*Y^3+1))).erase 0,
    ZMod.stdAddChar (-(4*k)) * (Complex.normSq (∑ m ∈ A Y,
      ZMod.stdAddChar ((m : ZMod (4*Y^3+1))*k)) : ℂ)).re
  let cert (Y x : ℕ) : Prop := ∃ a b c : ℕ, a≤Y ∧ b≤Y ∧ c≤Y ∧
    2*Y^2≤a*b*c ∧ a*b*c∣x
  let shell (Y x : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ p∣x ∧ Y<2*p^3 ∧ p^3≤Y
  let I (Y : ℕ) := Icc (Y^3+9) (2*Y^3-9)
  let F (Y : ℕ) := ((I Y).filter (fun m => ∀ i<9, cert Y (m-i))).card
  let B (Y : ℕ) := ((I Y).filter (fun m => ∀ i<9, fit Y (m-i))).card
  let E (Y : ℕ) := ((I Y).filter (fun m => ∃ i<9, shell Y (m-i))).card
  have counts (Y : ℕ) (hY : 16≤Y) :
      B Y ≤ F Y ∧ F Y ≤ B Y+E Y ∧ B Y ≤ (A Y).card ∧ (A Y).card ≤ 2*Y^3 := by
    have clean := NineWindows.bounds Y (cert Y) (fit Y) (shell Y) (fun _ lo hi => clean_row hY lo hi)
    have lag := congrArg Finset.card (NineWindows.lag_four Y (fit Y))
    change ((A Y).filter (fun m => m-4∈A Y)).card = B Y at lag
    refine ⟨clean.1,clean.2,?_,?_⟩
    · rw [←lag]
      exact card_filter_le _ _
    · refine (card_le_card (t := Icc (Y^3+5) (2*Y^3-9)) ?_).trans ?_
      · intro m hm
        simp only [A,mem_filter] at hm
        exact hm.1
      · rw [Nat.card_Icc]
        omega
  have s (Y : ℕ) (hY : 16≤Y) :
      ((4*Y^3+1 : ℕ) : ℝ) * (B Y : ℝ) = ((A Y).card : ℝ)^2 + V Y := by
    have freq := NineFourier.spectrum (M := 4*Y^3+1) (A Y) 4 (by
      intro m hm
      simp only [A,mem_filter,mem_Icc] at hm
      omega)
    have lag := congrArg Finset.card (NineWindows.lag_four Y (fit Y))
    change ((A Y).filter (fun m => m-4∈A Y)).card = B Y at lag
    rw [lag] at freq
    exact freq
  have rare (K : ℕ) : ∃ Z, ∀ Y ≥ Z, K*E Y ≤ Y^3 := by
    obtain ⟨Z,hZ⟩ := NineSmallRare.shell_window K
    refine ⟨Z,fun Y hy => le_trans (Nat.mul_le_mul_left K (card_le_card ?_)) (hZ Y hy)⟩
    intro m hm
    simpa only [I,shell,mem_filter] using hm
  have core := NineDensity.equivalence F (fun Y => (A Y).card) B E V counts rare s
  constructor
  · rintro ⟨C,hC⟩
    apply core.mp
    refine ⟨C,fun J => ?_⟩
    obtain ⟨Y,hJ,hY,good⟩ := hC J
    refine ⟨Y,hJ,hY,good.trans_le (Nat.mul_le_mul_left C (card_le_card ?_))⟩
    intro m hm
    simpa only [I,cert,mem_filter] using hm
  · intro children
    obtain ⟨C,hC⟩ := core.mpr children
    refine ⟨C,fun J => ?_⟩
    obtain ⟨Y,hJ,hY,good⟩ := hC J
    refine ⟨Y,hJ,hY,good.trans_le (Nat.mul_le_mul_left C (card_le_card ?_))⟩
    intro m hm
    simpa only [I,cert,mem_filter] using hm

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R2.H1 := fun a b => characterization.mpr ⟨a,b⟩

theorem converse : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R2.H1 → H1 ∧ H2 := characterization.mp

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R2_H1_R1
