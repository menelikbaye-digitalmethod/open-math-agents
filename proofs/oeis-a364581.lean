import OMAStatements.S_oeis_a364581
import Mathlib

/-!
# Closure of the equal iteration counts under multiplication by 7 and 2

Write F = psi ∘ phi and G = phi ∘ psi. On even inputs at least 4, the sum of
prime factors with multiplicity strictly decreases under either map. The
terminal values reached from these inputs are 3 for F and 2 for G.

Compare a trajectory from x with the trajectory from 7x. At each step the
latter is 6, 7, or 8 times the former. When the former stops, the latter has
three transitions left. For an even initial input, doubling commutes with
both maps until the terminal value, where one transition remains.
-/

namespace PsiIteration
open OMA.S_oeis_a364581 Finset
open scoped BigOperators

theorem psi_prime_mul {p n : ℕ} (hp : p.Prime) (hn : 0 < n) :
    psi (p*n) = (if p ∣ n then p else p+1) * psi n := by
  classical
  rw [psi, psi, Nat.primeFactors_mul hp.ne_zero hn.ne', hp.primeFactors]
  by_cases h : p ∣ n
  · have mem := (Nat.mem_primeFactors.mpr ⟨hp,h,hn.ne'⟩)
    simp [h,mem,Nat.mul_div_assoc _ (Nat.prod_primeFactors_dvd n),Nat.mul_assoc]
  · have mem : p ∉ n.primeFactors := fun hp => h (Nat.dvd_of_mem_primeFactors hp)
    simp [h,mem,Finset.prod_insert,Nat.mul_div_mul_left _ _ hp.pos,Nat.mul_left_comm]

theorem psi_pos {n : ℕ} (hn : 0 < n) : 0 < psi n := by
  classical
  have h := Nat.prod_primeFactors_dvd n
  have nz : 0 < ∏ p ∈ n.primeFactors, p := Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  exact Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hn h) nz) (Finset.prod_pos (fun _ _ => by omega))

theorem psi_three {n : ℕ} (hd : 2 ∣ n) (hn : 0 < n) : 3 ∣ psi n := by
  have hp : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hd,hn.ne'⟩
  apply dvd_mul_of_dvd_right _ _
  exact Finset.dvd_prod_of_mem (fun p : ℕ => p+1) hp

theorem psi_even {n : ℕ} (hn : 2 < n) : 2 ∣ psi n := by
  by_cases oddFactor : ∃ p ∈ n.primeFactors, p ≠ 2
  · obtain ⟨p,hp,ne⟩ := oddFactor
    have prime := Nat.prime_of_mem_primeFactors hp
    have odd := prime.odd_of_ne_two ne
    have he : 2 ∣ p+1 := by obtain ⟨k,hk⟩ := odd; omega
    apply dvd_mul_of_dvd_right _ _
    exact he.trans (Finset.dvd_prod_of_mem (fun p : ℕ => p+1) hp)
  · have e : n.primeFactors = {2} := by
      have np := (Nat.minFac_prime (by omega : n ≠ 1))
      have nm : n.minFac ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨np,Nat.minFac_dvd _,by omega⟩
      have two : n.minFac = 2 := by_contra fun h => oddFactor ⟨_,nm,h⟩
      ext p
      simp only [Finset.mem_singleton]
      exact ⟨fun hm => by_contra fun h => oddFactor ⟨_,hm,h⟩,fun eq => eq ▸ two ▸ nm⟩
    have hpow := Nat.prod_factorization_pow_eq_self (by omega : n ≠ 0)
    change (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n at hpow
    rw [e,Finset.prod_singleton] at hpow
    obtain ⟨k, hk⟩ : ∃ k, n.factorization 2 = k+2 := by
      have h : 2 ≤ n.factorization 2 := by
        by_contra! h
        rcases (show n.factorization 2 = 0 ∨ n.factorization 2 = 1 by omega) with h|h <;> simp [h] at hpow <;> omega
      exact ⟨_,(Nat.sub_add_cancel h).symm⟩
    have ep : n = 2 * (2 * 2^k) := by rw [← hpow,hk]; ring
    rw [ep, psi_prime_mul Nat.prime_two (by positivity),if_pos (dvd_mul_right _ _)]
    exact dvd_mul_right _ _

/-- The sum of prime factors with multiplicity. -/
def weight (n : ℕ) : ℕ := n.primeFactorsList.sum

theorem weight_prime {p : ℕ} (hp : p.Prime) : weight p = p := by
  simp [weight,Nat.primeFactorsList_prime hp]

theorem weight_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    weight (a*b) = weight a + weight b := by
  simpa [weight] using (Nat.perm_primeFactorsList_mul ha.ne' hb.ne').sum_eq

theorem weight_le (n : ℕ) : weight n ≤ n := by
  by_cases hz : n=0
  · subst n; simp [weight]
  have bound (L : List ℕ) (hp : ∀ p ∈ L, 2 ≤ p) : L.sum ≤ L.prod := by
    induction L with
    | nil => simp
    | cons p ps ih =>
      have one := hp p (by simp)
      have tail := ih (fun q hh => hp q (by simp [hh]))
      cases ps with
      | nil => simp
      | cons q qs =>
        have two := hp q (by simp)
        have twoTail : 2 ≤ (q::qs).prod := by simp only [List.sum_cons] at tail; omega
        have mult (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) : a+b ≤ a*b := by
          obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le ha
          obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hb
          nlinarith
        exact (Nat.add_le_add_left tail p).trans (mult _ _ one twoTail)
  exact (bound n.primeFactorsList (fun p hp => (Nat.prime_of_mem_primeFactorsList hp).two_le)).trans_eq
    (Nat.prod_primeFactorsList hz)

private theorem weight_prod (s : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ x∈s, 0 < f x) :
    weight (∏ x∈s, f x) = ∑ x∈s, weight (f x) := by
  induction s using Finset.induction_on with
  | empty => simp [weight]
  | @insert a s ha ih =>
    have hs : ∀ x ∈ s, 0 < f x := fun x hx => hf x (mem_insert_of_mem hx)
    rw [prod_insert ha,sum_insert ha,weight_mul (hf _ (mem_insert_self _ _)) (prod_pos hs),ih hs]

private theorem weight_formula {n : ℕ} (hn : 0 < n) (f : ℕ → ℕ)
    (hf : ∀ p ∈ n.primeFactors, 0 < f p) :
    weight ((n / ∏ p ∈ n.primeFactors,p) * ∏ p ∈ n.primeFactors,f p) =
      weight (n / ∏ p ∈ n.primeFactors,p) + ∑ p ∈ n.primeFactors,weight (f p) := by
  have rad := Nat.prod_primeFactors_dvd n
  have pos := prod_pos (s := n.primeFactors) (f := id)
    (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  rw [weight_mul (Nat.div_pos (Nat.le_of_dvd hn rad) pos) (prod_pos hf),weight_prod _ _ hf]

private theorem weight_parts {n : ℕ} (hn : 0 < n) :
    weight n = weight (n / ∏ p ∈ n.primeFactors, p) + ∑ p∈n.primeFactors, p := by
  have eq := weight_formula hn id (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  simpa only [id_eq,Nat.div_mul_cancel (Nat.prod_primeFactors_dvd n),
    Finset.sum_congr rfl (fun p hp => weight_prime (Nat.prime_of_mem_primeFactors hp))] using eq

theorem totient_loss {n : ℕ} (hn : 0 < n) :
    weight n.totient + n.primeFactors.card + (if 2 ∣ n then 1 else 0) ≤ weight n := by
  have each (p : ℕ) (hp : p ∈ n.primeFactors) :
      weight (p-1) + 1 + (if p=2 then 1 else 0) ≤ p := by
    by_cases e : p=2
    · subst p; decide +kernel
    · have := (Nat.prime_of_mem_primeFactors hp).two_le
      have := weight_le (p-1)
      simp [e]; omega
  have total := Finset.sum_le_sum each
  simp only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one,Finset.sum_ite_eq',
    Nat.mem_primeFactors,Nat.prime_two, true_and] at total
  simp [hn.ne'] at total
  rw [Nat.totient_eq_div_primeFactors_mul,weight_formula hn _ (fun p hp => by
    have := (Nat.prime_of_mem_primeFactors hp).two_le; omega),weight_parts hn]
  omega

theorem psi_gain {n : ℕ} (hn : 0 < n) :
    weight (psi n) ≤ weight n + (if 2 ∣ n then 1 else 0) + (if 3 ∣ n then 1 else 0) := by
  have each (p : ℕ) (hp : p ∈ n.primeFactors) :
      weight (p+1) ≤ p+(if p=2 then 1 else 0)+(if p=3 then 1 else 0) := by
    by_cases h2 : p=2
    · subst p; decide +kernel
    by_cases h3 : p=3
    · subst p; decide +kernel
    have prime := Nat.prime_of_mem_primeFactors hp
    obtain ⟨k,hk⟩ := prime.odd_of_ne_two h2
    have pos := prime.two_le
    rw [show p+1 = 2*(k+1) by omega,weight_mul (by decide) (by omega),weight_prime Nat.prime_two]
    have := weight_le (k+1)
    simp [h2,h3]; omega
  have total := Finset.sum_le_sum each
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Nat.mem_primeFactors,Nat.prime_two,
    Nat.prime_three,true_and] at total
  simp [hn.ne'] at total
  rw [psi,weight_formula hn _ (fun _ _ => by omega),weight_parts hn]
  omega

def F (x : ℕ) := psi x.totient
def G (x : ℕ) := (psi x).totient

theorem psi_large {n : ℕ} (hn : 2 < n) : 2 < psi n := by
  have prime := Nat.minFac_prime (by omega : n ≠ 1)
  have mem : n.minFac ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨prime,Nat.minFac_dvd _,by omega⟩
  have dv : n.minFac+1 ∣ psi n := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun p : ℕ => p+1) mem) _
  have := Nat.le_of_dvd (psi_pos (by omega : 0<n)) dv
  have := prime.two_le
  omega

theorem f_image {n : ℕ} (hn : 2 < n) : 3 ∣ F n ∧ (F n=3 ∨ 2 ∣ F n ∧ 4 ≤ F n) := by
  have pos : 0 < n.totient := Nat.totient_pos.mpr (by omega)
  have ev := (Nat.totient_even hn).two_dvd
  have three := psi_three ev pos
  refine ⟨three,?_⟩
  by_cases e : n.totient=2
  · left; rw [F,e]; decide +kernel
  · have large : 2 < n.totient := by omega
    have even := psi_even large
    exact Or.inr ⟨even,by change 4 ≤ psi n.totient; have := psi_large large; omega⟩

theorem g_image {n : ℕ} (hn : 2 < n) : 2 ∣ G n ∧ 2 ≤ G n := by
  have pos : 0 < (psi n).totient := Nat.totient_pos.mpr (psi_pos (by omega))
  have ev := (Nat.totient_even (psi_large hn)).two_dvd
  exact ⟨ev,by change 2 ≤ (psi n).totient; omega⟩

theorem f_decreases {n : ℕ} (hn : 4 ≤ n) (ev : 2 ∣ n) : weight (F n) < weight n := by
  have ph := totient_loss (n := n) (by omega)
  have ga := psi_gain (Nat.totient_pos.mpr (by omega : 0<n))
  have ep := (Nat.totient_even (by omega : 2<n)).two_dvd
  simp only [ev,ep,if_true] at ph ga
  change weight (psi n.totient) < weight n
  have m2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,ev,(by omega : n≠0)⟩
  have non := Finset.card_pos.mpr ⟨2,m2⟩
  by_cases hd : 3 ∣ n.totient
  · have big : 2 ≤ n.primeFactors.card := by
      by_contra! small
      have e : n.primeFactors = {2} := Finset.eq_of_subset_of_card_le
        (s := ({2} : Finset ℕ)) (t := n.primeFactors) (Finset.singleton_subset_iff.mpr m2) (by simp; omega) |>.symm
      have phi : n.totient = n/2 := by rw [Nat.totient_eq_div_primeFactors_mul,e]; simp
      have dvd : 3 ∣ n := by
        rw [phi] at hd
        exact hd.trans (Nat.div_dvd_of_dvd ev)
      have m3 := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,dvd,(by omega : n≠0)⟩
      simp [e] at m3
    simp only [hd,if_true] at ga
    omega
  · simp only [hd,if_false] at ga
    omega

theorem g_decreases {n : ℕ} (hn : 4 ≤ n) (ev : 2 ∣ n) : weight (G n) < weight n := by
  have pos := psi_pos (by omega : 0<n)
  have e2 := psi_even (by omega : 2<n)
  have e3 := psi_three ev (by omega)
  have h2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,e2,pos.ne'⟩
  have h3 := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,e3,pos.ne'⟩
  have sub : ({2,3} : Finset ℕ) ⊆ (psi n).primeFactors := by
    intro p hp; simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl <;> assumption
  have big : 2 ≤ (psi n).primeFactors.card := by simpa using Finset.card_le_card sub
  have a := psi_gain (n := n) (by omega)
  have b := totient_loss pos
  simp only [e2,ev,if_true] at a b
  change weight (psi n).totient < weight n
  split at a <;> omega

theorem f_moves {n : ℕ} (hn : 4 ≤ n) : F n ≠ n := by
  by_cases ev : 2 ∣ n
  · exact fun eq => (Nat.ne_of_lt (f_decreases hn ev)) (congrArg weight eq)
  · obtain ⟨_,h|⟨h,_⟩⟩ := f_image (by omega : 2<n) <;> omega

theorem g_moves {n : ℕ} (hn : 3 ≤ n) : G n ≠ n := by
  by_cases ev : 2 ∣ n
  · exact fun eq => (Nat.ne_of_lt (g_decreases (by omega) ev)) (congrArg weight eq)
  · have := (g_image (by omega : 2<n)).1; omega
private lemma psi2 {x : ℕ} (h : 2 ∣ x) (pos : 0<x) : psi (2*x) = 2*psi x := by
  rw [psi_prime_mul Nat.prime_two pos,if_pos h]
private lemma phi2 {x : ℕ} (h : 2 ∣ x) : (2*x).totient = 2*x.totient :=
  Nat.totient_mul_of_prime_of_dvd Nat.prime_two h
private theorem psi8 {x : ℕ} (h : 2 ∣ x) (pos : 0<x) : psi (8*x) = 8*psi x := by
  rw [show 8*x = 2*(2*(2*x)) by ring,psi2 (dvd_mul_right _ _) (by positivity),
    psi2 (dvd_mul_right _ _) (by positivity),psi2 h pos]
  ring
private theorem phi8 {x : ℕ} (h : 2 ∣ x) : (8*x).totient = 8*x.totient := by
  rw [show 8*x = 2*(2*(2*x)) by ring,phi2 (dvd_mul_right _ _),
    phi2 (dvd_mul_right _ _),phi2 h]
  ring
private theorem psi6 {x : ℕ} (h : 2 ∣ x) (pos : 0<x) :
    psi (6*x) = (if 3∣x then 6 else 8)*psi x := by
  rw [show 6*x = 2*(3*x) by ring,psi2 (dvd_mul_of_dvd_right h _) (by positivity),
    psi_prime_mul Nat.prime_three pos]
  split <;> ring
private theorem phi6 {x : ℕ} (h : 2 ∣ x) :
    (6*x).totient = (if 3∣x then 6 else 4)*x.totient := by
  rw [show 6*x = 2*(3*x) by ring,phi2 (dvd_mul_of_dvd_right h _)]
  split
  · rename_i hh
    rw [Nat.totient_mul_of_prime_of_dvd Nat.prime_three hh]; ring
  · rename_i hh
    rw [Nat.totient_mul_of_prime_of_not_dvd Nat.prime_three hh]; ring

theorem scale_f2 {x : ℕ} (hx : 2<x) (h : 2∣x) : F (2*x)=2*F x := by
  rw [F,F,phi2 h,psi2 (Nat.totient_even hx).two_dvd (Nat.totient_pos.mpr (by omega))]
theorem scale_g2 {x : ℕ} (hx : 2<x) (h : 2∣x) : G (2*x)=2*G x := by
  rw [G,G,psi2 h (by omega),phi2 (psi_even hx)]
theorem scale_f8 {x : ℕ} (hx : 2<x) (h : 2∣x) : F (8*x)=8*F x := by
  rw [F,F,phi8 h,psi8 (Nat.totient_even hx).two_dvd (Nat.totient_pos.mpr (by omega))]
theorem scale_g8 {x : ℕ} (hx : 2<x) (h : 2∣x) : G (8*x)=8*G x := by
  rw [G,G,psi8 h (by omega),phi8 (psi_even hx)]
theorem scale_f6 {x : ℕ} (hx : 2<x) (h : 2∣x) (three : 3∣x) :
    F (6*x)=6*F x ∨ F (6*x)=8*F x := by
  unfold F
  rw [phi6 h,if_pos three,psi6 (Nat.totient_even hx).two_dvd (Nat.totient_pos.mpr (by omega))]
  split <;> simp
theorem scale_g6 {x : ℕ} (hx : 2<x) (h : 2∣x) : G (6*x)=6*G x ∨ G (6*x)=8*G x := by
  unfold G
  rw [psi6 h (by omega)]
  split
  · left; rw [phi6 (psi_even hx),if_pos (psi_three h (by omega))]
  · right; exact phi8 (psi_even hx)

theorem scale_f7 {x : ℕ} (hx : 2<x) :
    (F (7*x)=7*F x ∧ F x ≠ 3) ∨ F (7*x)=6*F x ∨ F (7*x)=8*F x := by
  unfold F
  have pos := Nat.totient_pos.mpr (show 0<x by omega)
  by_cases dv : 7∣x
  · rw [Nat.totient_mul_of_prime_of_dvd (by decide : Nat.Prime 7) dv,psi_prime_mul (by decide) pos]
    split
    · rename_i seven
      have mem : 7 ∈ x.totient.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,seven,pos.ne'⟩
      have e : 8 ∣ psi x.totient := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun p : ℕ => p+1) mem) _
      exact Or.inl ⟨rfl,by omega⟩
    · exact Or.inr (Or.inr rfl)
  · rw [Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 7) dv]
    change _ ∨ psi (6*x.totient)=_ ∨ _
    rw [psi6 (Nat.totient_even hx).two_dvd pos]
    split <;> simp
theorem scale_g7 {x : ℕ} (hx : 2<x) :
    G (7*x)=7*G x ∨ G (7*x)=6*G x ∨ G (7*x)=8*G x := by
  unfold G
  rw [psi_prime_mul (by decide) (by omega)]
  split
  · by_cases dv : 7∣psi x
    · left; exact Nat.totient_mul_of_prime_of_dvd (by decide) dv
    · right; left; exact Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 7) dv
  · exact Or.inr (Or.inr (phi8 (psi_even hx)))

/-- A trajectory whose first fixed point occurs after exactly d transitions. -/
inductive Stops (f : ℕ → ℕ) : ℕ → ℕ → Prop
  | halt {x} (eq : f x = x) : Stops f x 0
  | next {x d} (ne : f x ≠ x) (tail : Stops f (f x) d) : Stops f x (d+1)

private theorem stop_spec {f x d} (h : Stops f x d) :
    f^[d+1] x = f^[d] x ∧ ∀ j < d, f^[j+1] x ≠ f^[j] x := by
  induction h with
  | halt eq => simp [eq]
  | @next x d ne tail ih =>
    constructor
    · exact ih.1
    · intro j hj
      cases j with
      | zero => exact ne
      | succ j => exact ih.2 j (by omega)

theorem count_eq {f x d} (h : Stops f x d) : iterCount f x = (d : ℤ) + 1 := by
  classical
  have spec := stop_spec h
  have ex : ∃ i, f^[i+1] x = f^[i] x := ⟨d,spec.1⟩
  have eq : Nat.find ex = d := by
    apply le_antisymm (Nat.find_min' ex spec.1)
    by_contra! lt
    exact spec.2 _ lt (Nat.find_spec ex)
  rw [iterCount,dif_pos ex,eq]

/-- Coupled trajectories are advanced together, preserving a prescribed extra length. -/
def Coupled (f : ℕ → ℕ) (allowed : ℕ → ℕ → Prop) (x : ℕ) : Prop :=
  ∃ d, Stops f x d ∧ ∀ c, allowed x c → Stops f (c*x) (d + if c=2 then 1 else 3)

theorem coupleStep {f : ℕ → ℕ} {allowed : ℕ → ℕ → Prop} {x : ℕ}
    (ne : f x ≠ x) (next : Coupled f allowed (f x))
    (step : ∀ c, allowed x c → f (c*x) ≠ c*x ∧
        ∃ b, allowed (f x) b ∧ (c=2 ↔ b=2) ∧ f (c*x)=b*f x) : Coupled f allowed x := by
  obtain ⟨d,hd,hs⟩ := next
  refine ⟨d+1,.next ne hd,?_⟩
  intro c hc
  obtain ⟨hneq,b,hb,ht,eq⟩ := step c hc
  have tail := hs b hb
  rw [← eq] at tail
  have result := Stops.next hneq tail
  convert result using 1
  by_cases h : c=2 <;> simp_all

private def AF (x c : ℕ) : Prop := c=2 ∨ c=8 ∨ (c=6 ∧ 3∣x) ∨ (c=7 ∧ x≠3)
private def AG (_ c : ℕ) : Prop := c=2 ∨ c=8 ∨ c=6 ∨ c=7

private theorem baseF : Coupled F AF 3 := by
  refine ⟨0,.halt (by decide +kernel),?_⟩
  intro c hc
  rcases hc with rfl|rfl|⟨rfl,_⟩|⟨_,h⟩
  all_goals first | contradiction | (repeat' apply Stops.next (by decide +kernel)); exact Stops.halt (by decide +kernel)

private theorem baseG : Coupled G AG 2 := by
  refine ⟨0,.halt (by decide +kernel),?_⟩
  intro c hc
  rcases hc with rfl|rfl|rfl|rfl
  all_goals (repeat' apply Stops.next (by decide +kernel)); exact Stops.halt (by decide +kernel)

private theorem extendF {x : ℕ} (hx : 4 ≤ x) (ev : 2∣x)
    (next : Coupled F AF (F x)) : Coupled F AF x := by
  apply coupleStep (f_moves hx) next
  have ht : 2 < x := by omega
  have m3 := (f_image ht).1
  intro c hc
  rcases hc with rfl|rfl|⟨rfl,h3⟩|⟨rfl,_⟩
  · exact ⟨f_moves (by omega),2,Or.inl rfl,by decide,scale_f2 ht ev⟩
  · exact ⟨f_moves (by omega),8,Or.inr (Or.inl rfl),by decide,scale_f8 ht ev⟩
  · refine ⟨f_moves (by omega),?_⟩
    rcases scale_f6 ht ev h3 with h|h
    · exact ⟨6,Or.inr (Or.inr (Or.inl ⟨rfl,m3⟩)),by decide,h⟩
    · exact ⟨8,Or.inr (Or.inl rfl),by decide,h⟩
  · refine ⟨f_moves (by omega),?_⟩
    rcases scale_f7 ht with ⟨h,ne⟩|h|h
    · exact ⟨7,Or.inr (Or.inr (Or.inr ⟨rfl,ne⟩)),by decide,h⟩
    · exact ⟨6,Or.inr (Or.inr (Or.inl ⟨rfl,m3⟩)),by decide,h⟩
    · exact ⟨8,Or.inr (Or.inl rfl),by decide,h⟩

private theorem extendG {x : ℕ} (hx : 4 ≤ x) (ev : 2∣x)
    (next : Coupled G AG (G x)) : Coupled G AG x := by
  apply coupleStep (g_moves (by omega)) next
  have ht : 2 < x := by omega
  intro c hc
  rcases hc with rfl|rfl|rfl|rfl
  · exact ⟨g_moves (by omega),2,Or.inl rfl,by decide,scale_g2 ht ev⟩
  · exact ⟨g_moves (by omega),8,Or.inr (Or.inl rfl),by decide,scale_g8 ht ev⟩
  · refine ⟨g_moves (by omega),?_⟩
    rcases scale_g6 ht ev with h|h
    · exact ⟨6,Or.inr (Or.inr (Or.inl rfl)),by decide,h⟩
    · exact ⟨8,Or.inr (Or.inl rfl),by decide,h⟩
  · refine ⟨g_moves (by omega),?_⟩
    rcases scale_g7 ht with h|h|h
    · exact ⟨7,Or.inr (Or.inr (Or.inr rfl)),by decide,h⟩
    · exact ⟨6,Or.inr (Or.inr (Or.inl rfl)),by decide,h⟩
    · exact ⟨8,Or.inr (Or.inl rfl),by decide,h⟩

private theorem coupledF (x : ℕ) (dom : x=3 ∨ 2∣x ∧ 4≤x) : Coupled F AF x := by
  rcases dom with rfl|⟨ev,hx⟩
  · exact baseF
  · exact extendF hx ev (coupledF (F x) (f_image (by omega)).2)
termination_by weight x
decreasing_by exact f_decreases hx ev

private theorem coupledG (x : ℕ) (ev : 2∣x) (pos : 2≤x) : Coupled G AG x := by
  by_cases eq : x=2
  · subst x; exact baseG
  · have hx : 4≤x := by omega
    exact extendG hx ev (coupledG (G x) (g_image (by omega)).1 (g_image (by omega)).2)
termination_by weight x
decreasing_by exact g_decreases hx ev

/-- At an arbitrary starting point, advance once into the coupled even trajectories. -/
private theorem sevenF {x : ℕ} (hx : 4≤x) : iterCount F (7*x) = iterCount F x + 3 := by
  have ht : 2<x := by omega
  obtain ⟨d,base,scaled⟩ := coupledF (F x) (f_image ht).2
  have tail : Stops F (F (7*x)) (d+3) := by
    rcases scale_f7 ht with ⟨h,ne⟩|h|h
    · rw [h]; exact scaled 7 (Or.inr (Or.inr (Or.inr ⟨rfl,ne⟩)))
    · rw [h]; exact scaled 6 (Or.inr (Or.inr (Or.inl ⟨rfl,(f_image ht).1⟩)))
    · rw [h]; exact scaled 8 (Or.inr (Or.inl rfl))
  rw [count_eq (Stops.next (f_moves (by omega)) tail),count_eq (Stops.next (f_moves hx) base)]
  omega

private theorem sevenG {x : ℕ} (hx : 4≤x) : iterCount G (7*x) = iterCount G x + 3 := by
  have ht : 2<x := by omega
  obtain ⟨d,base,scaled⟩ := coupledG (G x) (g_image ht).1 (g_image ht).2
  have tail : Stops G (G (7*x)) (d+3) := by
    rcases scale_g7 ht with h|h|h
    · rw [h]; exact scaled 7 (Or.inr (Or.inr (Or.inr rfl)))
    · rw [h]; exact scaled 6 (Or.inr (Or.inr (Or.inl rfl)))
    · rw [h]; exact scaled 8 (Or.inr (Or.inl rfl))
  rw [count_eq (Stops.next (g_moves (by omega)) tail),count_eq (Stops.next (g_moves (by omega)) base)]
  omega

private theorem twoF {x : ℕ} (hx : 4≤x) (ev : 2∣x) : iterCount F (2*x) = iterCount F x + 1 := by
  obtain ⟨d,base,scaled⟩ := coupledF x (Or.inr ⟨ev,hx⟩)
  rw [count_eq (scaled 2 (Or.inl rfl)),count_eq base]; simp

private theorem twoG {x : ℕ} (hx : 4≤x) (ev : 2∣x) : iterCount G (2*x) = iterCount G x + 1 := by
  obtain ⟨d,base,scaled⟩ := coupledG x ev (by omega)
  rw [count_eq (scaled 2 (Or.inl rfl)),count_eq base]; simp

private theorem small {k : ℕ} (hk : IsTerm k) (h : 1<k) : 4≤k := by
  have eq : iterCount F k = iterCount G k := hk.2
  by_contra! lt
  rcases (show k=2 ∨ k=3 by omega) with rfl|rfl
  · have f : Stops F 2 1 := .next (by decide +kernel) (.halt (by decide +kernel))
    have g : Stops G 2 0 := .halt (by decide +kernel)
    rw [count_eq f,count_eq g] at eq; omega
  · have f : Stops F 3 0 := .halt (by decide +kernel)
    have g : Stops G 3 1 := .next (by decide +kernel) (.halt (by decide +kernel))
    rw [count_eq f,count_eq g] at eq; omega

end PsiIteration

open OMA.S_oeis_a364581 PsiIteration in
theorem OMA.solution : type_of% @OMA.S_oeis_a364581.main := by
  constructor
  · intro k hk h
    have sz := small hk h
    refine ⟨by omega,?_⟩
    change iterCount F (7*k) = iterCount G (7*k)
    rw [sevenF sz,sevenG sz,show iterCount F k = iterCount G k from hk.2]
  · intro k hk even
    have pos := hk.1
    have ev := even.two_dvd
    have sz := small hk (by omega)
    refine ⟨by omega,?_⟩
    change iterCount F (2*k) = iterCount G (2*k)
    rw [twoF sz ev,twoG sz ev,show iterCount F k = iterCount G k from hk.2]
