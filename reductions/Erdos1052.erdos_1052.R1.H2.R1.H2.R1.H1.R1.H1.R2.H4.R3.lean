import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2
import Mathlib

/-!
# Two small divisors in the nonlinear 223-supplier branch

Under the H4 hypotheses either
607 or 991 divides the unitary perfect number. This leaves two disjoint
families of potential unbounded exponents. In each family the prime divisors below
2100 are determined exactly. The initial table of eleven candidates comes
from @Pixelstorm44, H4.R2 (PR #49588).

The transfer argument and small-divisor thresholds are adapted from the
reductions by @adammcarter, R1.H2.R1.H1.R1 (master_gen) and R1.H2.R1.H2.R1.H1.R1
(core19_31_a, Q19f and R31f). The Mersenne tail constant and even stronger
smooth-terminal and repeated-prime estimates previously occur in
@adammcarter's proof of R1.H2.R1.H2.R1.H2.R1.H1, commit 8057b6fc489.
Here a unique nonlinear supplier of 223 changes the transfer at 7 and 223.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2_H4_R3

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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n →
    (∃ p, (p ∈ n.primeFactors ∧ 223 ∣ p^n.factorization p+1 ∧
      Odd (n.factorization p) ∧ ¬ 223 ∣ n.factorization p) ∧ 2100 ≤ p ∧ p % 3 = 1 ∧ ¬ 223 ∣ p+1 ∧
      orderOf ((p : ZMod 223)^2) ∈ ({3,37,111} : Finset ℕ) ∧ orderOf ((p : ZMod 223)^2) ∣ n.factorization p) → 607 ∣ n → (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 → q ∈ ([2,3,5,7,19,31,223,607] : List ℕ)) → padicValNat 2 n ≤ A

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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n →
    (∃ p, (p ∈ n.primeFactors ∧ 223 ∣ p^n.factorization p+1 ∧
      Odd (n.factorization p) ∧ ¬ 223 ∣ n.factorization p) ∧ 2100 ≤ p ∧ p % 3 = 1 ∧ ¬ 223 ∣ p+1 ∧
      orderOf ((p : ZMod 223)^2) ∈ ({3,37,111} : Finset ℕ) ∧ orderOf ((p : ZMod 223)^2) ∣ n.factorization p) → 991 ∣ n → (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 → q ∈ ([2,3,5,7,19,31,223,991] : List ℕ)) → padicValNat 2 n ≤ A

section Proof
namespace SmoothTerminalMass
open Finset

private lemma complement_bound {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (range : ∀i∈s, 0≤f i ∧ f i≤1) :
    1-∑i∈s,f i ≤ ∏i∈s,(1-f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hr := range i (mem_insert_self _ _)
    have hs (j : ι) (hj : j∈s) := range j (mem_insert_of_mem hj)
    have hn := Finset.sum_nonneg (fun j hj => (hs j hj).1)
    have hmul := mul_le_mul_of_nonneg_left (ih hs) (sub_nonneg.mpr hr.2)
    rw [sum_insert hi,prod_insert hi]
    nlinarith [mul_nonneg hr.1 hn]

private lemma finite_harmonic {S X : Finset ℕ} (ps : ∀s∈S,s.Prime) (two : 2∉S)
    (hX : ∀x∈X, x∈Nat.factoredNumbers (insert 2 S)) :
    (∑x∈X,(x:ℝ)⁻¹) ≤ 2 * ∏s∈S,(1-(s:ℝ)⁻¹)⁻¹ := by
  classical
  let f : ℕ →* ℝ := invMonoidHom.comp (Nat.castRingHom ℝ).toMonoidHom
  have val (x : ℕ) : f x = (x:ℝ)⁻¹ := rfl
  have valid {p : ℕ} (hp : p.Prime) : ‖f p‖<1 := by
    rw [val,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact (inv_lt_one₀ (by exact_mod_cast hp.pos)).mpr (by exact_mod_cast hp.one_lt)
  obtain ⟨_,general⟩ := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f:=f) (fun {_} hp => valid hp) (insert 2 S)
  have only : (insert 2 S).filter Nat.Prime = insert 2 S := Finset.filter_eq_self.mpr (fun p hp => by
    rcases mem_insert.mp hp with rfl|h; exact Nat.prime_two; exact ps _ h)
  rw [only,prod_insert two] at general
  let X' := X.subtype (fun x => x∈Nat.factoredNumbers (insert 2 S))
  have ss := general.summable.sum_le_tsum X' (fun p _ => (show 0≤f p.val by rw [val]; positivity))
  rw [general.tsum_eq] at ss
  rw [←Finset.sum_subtype_of_mem (s:=X) (fun x => (x:ℝ)⁻¹) hX]
  norm_num [X',val] at ss ⊢
  exact ss

private lemma charged_reciprocals {A S : Finset ℕ} (ps : ∀s∈S,s.Prime) (two : 2∉S)
    (ha : ∀x∈A,x∈Nat.factoredNumbers (insert 2 S)) (hit : ∀x∈A,∃s∈S,s∣x) :
    (∑x∈A,(x:ℝ)⁻¹) ≤ (∑s∈S,(s:ℝ)⁻¹) * (2*∏s∈S,(1-(s:ℝ)⁻¹)⁻¹) := by
  classical
  choose! f fs fd using hit
  let g (x : ℕ) := (f x,x/f x)
  let X := A.image (fun x => x/f x)
  have mult (x : ℕ) (hx : x∈A) : f x*(x/f x)=x := Nat.mul_div_cancel' (fd x hx)
  have inj : Set.InjOn g (↑A) := by
    intro x hx y hy h; exact (mult x hx).symm.trans ((congrArg (fun z : ℕ×ℕ => z.1*z.2) h).trans (mult y hy))
  let w (z : ℕ×ℕ) : ℝ := (z.1:ℝ)⁻¹*(z.2:ℝ)⁻¹
  have sub : A.image g ⊆ S ×ˢ X := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨fs x hx,mem_image_of_mem _ hx⟩
  have hxS (x : ℕ) (hx : x∈X) : x∈Nat.factoredNumbers (insert 2 S) := by
    obtain ⟨a,haA,rfl⟩ := mem_image.mp hx
    obtain ⟨apos,asub⟩ := Nat.mem_factoredNumbers_iff_primeFactors_subset.mp (ha a haA)
    have dd : a/f a ∣ a := calc
      _ ∣ f a*(a/f a) := dvd_mul_left _ _
      _ = a := mult a haA
    have np : a/f a ≠ 0 := by intro z; have hm := mult a haA; rw [z,mul_zero] at hm; exact apos hm.symm
    exact Nat.mem_factoredNumbers_iff_primeFactors_subset.mpr ⟨np,(Nat.primeFactors_mono dd apos).trans asub⟩
  calc
    _ = ∑x∈A,w (g x) := Finset.sum_congr rfl (fun x hx => by
      change (x:ℝ)⁻¹ = (f x:ℝ)⁻¹*((x/f x:ℕ):ℝ)⁻¹
      rw [←mul_inv]; congr 1; exact_mod_cast (mult x hx).symm)
    _ = ∑z∈A.image g,w z := (Finset.sum_image inj).symm
    _ ≤ ∑z∈S ×ˢ X,w z := Finset.sum_le_sum_of_subset_of_nonneg sub (fun z _ _ => by dsimp [w]; positivity)
    _ = (∑s∈S,(s:ℝ)⁻¹)*(∑x∈X,(x:ℝ)⁻¹) := by rw [sum_product,sum_mul]; simp only [w,mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (finite_harmonic ps two hxS) (Finset.sum_nonneg (fun _ _ => by positivity))

private lemma first_order {ι : Type*} (A : Finset ι) (f : ι → ℝ) (h : ∀i∈A,0≤f i) :
    1+∑i∈A,f i ≤ ∏i∈A,(1+f i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    have h0 := h i (mem_insert_self _ _)
    have r (j : ι) (hj : j∈A) := h j (mem_insert_of_mem hj)
    have nonneg := Finset.sum_nonneg r
    have hmul := mul_le_mul_of_nonneg_left (ih r) (show 0≤1+f i by linarith)
    rw [sum_insert hi,prod_insert hi]
    nlinarith [mul_nonneg h0 nonneg]

theorem admissible_reciprocals (S : Finset ℕ) (hc : 2 ≤ S.card)
    (large : ∀s∈S,S.card+3 ≤ s) (admissible : ∏s∈S,((s:ℝ)+1)/((s:ℝ)-2-S.card) ≤ 2101/2097) :
    (∑s∈S,(s:ℝ)⁻¹) ≤ 4/10485 := by
  have s2 : (2:ℝ) ≤ S.card := by exact_mod_cast hc
  have h (s : ℕ) : 0 ≤ ((S.card:ℝ)+3)*(s:ℝ)⁻¹ := by positivity
  have hstep (s : ℕ) (hs : s∈S) :
      1+((S.card:ℝ)+3)*(s:ℝ)⁻¹ ≤ ((s:ℝ)+1)/((s:ℝ)-2-S.card) := by
    have l : (S.card:ℝ)+3≤ s := by exact_mod_cast large s hs
    have p : (0:ℝ)< s := by linarith
    rw [le_div_iff₀ (by linarith),←div_eq_mul_inv]
    field_simp
    nlinarith [sq_nonneg (S.card:ℝ)]
  have hm := (first_order S _ (fun s _ => h s)).trans ((Finset.prod_le_prod
    (fun (s : ℕ) _ => show 0 ≤ 1+((S.card:ℝ)+3)*(s:ℝ)⁻¹ by have := h s; linarith) hstep).trans admissible)
  rw [←Finset.mul_sum] at hm
  have nonneg : 0≤∑s∈S,(s:ℝ)⁻¹ := Finset.sum_nonneg (fun _ _ => by positivity)
  nlinarith [mul_nonneg (sub_nonneg.mpr s2) nonneg]

/-- The full terminal contribution, for arbitrary cardinality of the repeated-prime support. -/
theorem terminal_product (L S : Finset ℕ) (ps : ∀s∈S,s.Prime) (two : 2∉S)
    (ts : ∑s∈S,(s:ℝ)⁻¹ ≤ 4/10485)
    (hl : ∀p∈L, Odd p ∧ 3≤ p ∧ (p+1)/2 ∈ Nat.factoredNumbers (insert 2 S) ∧
      ∃s∈S,s∣(p+1)/2) :
    (∏p∈L,((p:ℝ)+1)/((p:ℝ)-1)) ≤ 100077/100000 := by
  classical
  let k (p : ℕ) := (p+1)/2
  let A := L.image k
  have key (p : ℕ) (hp : p∈L) : 2*k p=p+1 := by
    obtain ⟨m,hm⟩ := (hl p hp).1; unfold k; omega
  have inj : Set.InjOn k (↑L) := by
    intro x hx y hy eq; have h1:=key x hx; have h2:=key y hy; omega
  have hA (x : ℕ) (hx : x∈A) : x∈Nat.factoredNumbers (insert 2 S) ∧ ∃s∈S,s∣x := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    exact (hl p hp).2.2
  have cap := charged_reciprocals ps two (fun x hx => (hA x hx).1) (fun x hx => (hA x hx).2)
  have compr := complement_bound S (fun s => (s:ℝ)⁻¹) (fun s hs => ⟨by positivity,by
    have bound : (1:ℝ)≤ s := by exact_mod_cast (ps s hs).one_lt.le
    exact inv_le_one_of_one_le₀ bound⟩)
  have ep : (∏s∈S,(1-(s:ℝ)⁻¹)⁻¹) ≤ (1-4/10485:ℝ)⁻¹ := by
    rw [Finset.prod_inv_distrib]
    exact inv_anti₀ (by norm_num) (by linarith)
  have ep0 : 0 ≤ ∏s∈S,(1-(s:ℝ)⁻¹)⁻¹ := Finset.prod_nonneg fun s hs =>
    inv_nonneg.mpr (sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast (ps s hs).one_lt.le)))
  have loss : (∑p∈L,2/((p:ℝ)+1)) ≤ 153/200000 := by
    calc
      _ = ∑x∈A,(x:ℝ)⁻¹ := by
        rw [show A=L.image k from rfl,Finset.sum_image inj]
        apply Finset.sum_congr rfl
        intro p hp
        have pk : 0<k p := by have := key p hp; omega
        have kv : (2:ℝ)*k p=p+1 := by exact_mod_cast key p hp
        field_simp
        linarith
      _ ≤ _ := cap
      _ ≤ (4/10485)*(2*(1-4/10485:ℝ)⁻¹) := mul_le_mul ts (by linarith) (mul_nonneg (by norm_num) ep0) (by norm_num)
      _ ≤ _ := by norm_num
  have prodcomp := complement_bound L (fun p => 2/((p:ℝ)+1)) (fun p hp => ⟨by positivity,by
    have l : (3:ℝ)≤ p := by exact_mod_cast (hl p hp).2.1
    apply (div_le_iff₀ (by positivity)).mpr; linarith⟩)
  have prodEq : (∏p∈L,((p:ℝ)+1)/((p:ℝ)-1))=(∏p∈L,(1-2/((p:ℝ)+1)))⁻¹ := by
    rw [←Finset.prod_inv_distrib]; apply Finset.prod_congr rfl
    intro p hp
    have l : (3:ℝ)≤ p := by exact_mod_cast (hl p hp).2.1
    field_simp
    ring
  rw [prodEq]
  exact (inv_anti₀ (by norm_num : (0:ℝ)<1-153/200000) (by linarith)).trans (by norm_num)

/-- The Euler factors of the repeated primes themselves have a smaller combined contribution. -/
theorem repeated_product (S : Finset ℕ) (e : ℕ → ℕ) (large : ∀s∈S,2100≤ s)
    (repeated : ∀s∈S,2 ≤ e s) (ts : ∑s∈S,(s:ℝ)⁻¹ ≤ 4/10485) :
    (∏s∈S,(1+((s:ℝ)^(e s))⁻¹)) ≤ 1000001/1000000 := by
  let f (s : ℕ) := ((s:ℝ)^(e s))⁻¹
  have bound (s : ℕ) (hs : s∈S) : f s ≤ (1/2100)*(s:ℝ)⁻¹ := by
    have hl : (2100:ℝ)≤ s := by exact_mod_cast large s hs
    have p2 := pow_le_pow_right₀ (by linarith : (1:ℝ)≤ s) (repeated s hs)
    have prod : (2100:ℝ)*s ≤ (s:ℝ)^(e s) := by nlinarith [mul_nonneg (sub_nonneg.mpr hl) (show 0≤(s:ℝ) by positivity)]
    unfold f; rw [one_div,←mul_inv]; exact inv_anti₀ (by positivity) prod
  have ss : (∑s∈S,f s) ≤ (1/2100)*(4/10485) :=
    (Finset.sum_le_sum bound).trans (by rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left ts (by norm_num))
  have fr (s : ℕ) (hs : s∈S) : 0≤f s ∧ f s<1 := by
    have h : (2100:ℝ)≤ s := by exact_mod_cast large s hs
    have hl : (1:ℝ)< s := by linarith
    change 0≤((s:ℝ)^(e s))⁻¹ ∧ ((s:ℝ)^(e s))⁻¹<1
    exact ⟨by positivity,(inv_lt_one₀ (by positivity)).mpr (one_lt_pow₀ hl (by have := repeated s hs; omega))⟩
  have lo := complement_bound S f (fun s hs => ⟨(fr s hs).1,(fr s hs).2.le⟩)
  calc
    (∏s∈S,(1+f s)) ≤ ∏s∈S,(1-f s)⁻¹ := by
      apply Finset.prod_le_prod (fun s hs => by have := (fr s hs).1; linarith)
      intro s hs; rw [←one_div,le_div_iff₀ (sub_pos.mpr (fr s hs).2)]; nlinarith [sq_nonneg (f s)]
    _ = (∏s∈S,(1-f s))⁻¹ := Finset.prod_inv_distrib _
    _ ≤ (1-(1/2100)*(4/10485):ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
    _ ≤ _ := by norm_num

/-- The rational interface used for a terminal set of simple primes. -/
theorem nonmersenne_leaves {L S : Finset ℕ} (ps : ∀s∈S,s.Prime) (two : 2∉S)
    (card : 2≤S.card) (large : ∀s∈S,S.card+3≤ s)
    (admissible : ∏s∈S,((s:ℚ)+1)/((s:ℚ)-2-S.card) ≤ 2101/2097)
    (pr : ∀p∈L,p.Prime ∧ p≠2) (non : ∀p∈L,¬∃j : ℕ,p+1=2^j)
    (leaf : ∀p∈L,∀s : ℕ,s.Prime → s≠2 → s∣p+1 → s∈S) :
    (∏p∈L,((p:ℚ)+1)/((p:ℚ)-1)) ≤ 100077/100000 := by
  classical
  have admR : (∏s∈S,((s:ℝ)+1)/((s:ℝ)-2-S.card)) ≤ 2101/2097 := by
    have hh := (Rat.cast_le (K:=ℝ)).mpr admissible
    push_cast at hh
    exact hh
  have spec (p : ℕ) (hp : p∈L) : Odd p ∧ 3≤p ∧ (p+1)/2∈Nat.factoredNumbers (insert 2 S) ∧
      ∃s∈S,s∣(p+1)/2 := by
    obtain ⟨pp,p2⟩ := pr p hp
    have po := pp.odd_of_ne_two p2
    have pe : 2∣p+1 := by obtain ⟨q,hq⟩ := po; omega
    have ph := Nat.mul_div_cancel' pe
    have pos : 0<(p+1)/2 := by have := pp.two_le; omega
    have sub : (p+1).primeFactors ⊆ insert 2 S := by
      intro t ht; obtain ⟨tp,td,_⟩ := Nat.mem_primeFactors.mp ht
      by_cases eq : t=2
      · simp [eq]
      · exact Finset.mem_insert_of_mem (leaf p hp t tp eq td)
    have half : (p+1)/2∈Nat.factoredNumbers (insert 2 S) :=
      Nat.mem_factoredNumbers_iff_primeFactors_subset.mpr ⟨pos.ne',(Nat.primeFactors_mono (Nat.div_dvd_of_dvd pe) (by omega)).trans sub⟩
    refine ⟨po,by have := pp.two_le; omega,half,?_⟩
    by_contra! none
    have supp : (p+1).primeFactors = {2} := by
      ext t; rw [Finset.mem_singleton]
      constructor
      · intro ht
        by_contra ne
        obtain ⟨tp,td,_⟩ := Nat.mem_primeFactors.mp ht
        have hmul : t ∣ 2*((p+1)/2) := by rwa [ph]
        have ht' := (tp.dvd_mul.mp hmul).resolve_left ((Nat.prime_dvd_prime_iff_eq tp Nat.prime_two).not.mpr ne)
        exact none t (leaf p hp t tp ne td) ht'
      · rintro rfl; exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two,pe,by omega⟩
    have hrep := Nat.prod_primeFactors_pow_factorization (by omega : p+1≠0)
    rw [supp,Finset.prod_singleton] at hrep
    exact non p hp ⟨_,hrep⟩
  apply (Rat.cast_le (K:=ℝ)).mp
  push_cast
  exact terminal_product L S ps two (admissible_reciprocals S card large admR) spec

theorem repeated_ratio {S : Finset ℕ} {e : ℕ → ℕ} (card : 2≤S.card) (big : ∀s∈S,2100≤ s)
    (large : ∀s∈S,S.card+3≤ s) (exps : ∀s∈S,2≤e s)
    (admissible : ∏s∈S,((s:ℚ)+1)/((s:ℚ)-2-S.card) ≤ 2101/2097) :
    ((∏s∈S,(1+s^e s):ℕ):ℚ)/((∏s∈S,s^e s:ℕ):ℚ) ≤ 1000001/1000000 := by
  have admR : (∏s∈S,((s:ℝ)+1)/((s:ℝ)-2-S.card)) ≤ 2101/2097 := by
    have hh := (Rat.cast_le (K:=ℝ)).mpr admissible
    push_cast at hh
    exact hh
  have cap : (∏s∈S,(1+((s:ℚ)^(e s))⁻¹)) ≤ 1000001/1000000 := by
    apply (Rat.cast_le (K:=ℝ)).mp
    push_cast
    exact repeated_product S e big exps (admissible_reciprocals S card large admR)
  push_cast
  rw [←Finset.prod_div_distrib]
  refine le_trans (le_of_eq (Finset.prod_congr rfl ?_)) cap
  intro s hs
  have hn : (s:ℚ)≠0 := by have h := big s hs; exact_mod_cast (show s≠0 by omega)
  field_simp; ring

end SmoothTerminalMass
namespace SmoothMersenne
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
theorem mersenne_bound (β : ℕ → ℚ) (L : Finset ℕ) (hLp : ∀ q ∈ L, q.Prime)
    (hLm : ∀ q ∈ L, ∃ k, q + 1 = 2 ^ k)
    (hLβ : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) :
    ∏ q ∈ L, β q ≤ (β 3 * β 7 * β 31 * β 127) * ((8192/8190)*(32768/32767)) := by
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => q < 8191) β
  have hsmall : ∏ q ∈ L.filter (fun q => q < 8191), β q ≤ β 3 * β 7 * β 31 * β 127 := by
    have hsub : L.filter (fun q => q < 8191) ⊆ ({3, 7, 31, 127} : Finset ℕ) := by
      intro q hq
      obtain ⟨hqL, hlt⟩ := Finset.mem_filter.mp hq
      obtain ⟨k, hk⟩ := hLm q hqL
      have := mersenne_small (hLp q hqL) hk hlt
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact this
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun i hi => (hLβ i (Finset.mem_filter.mp hi).1).1.le) (fun i hi _ => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact h1.1
      · exact h1.2.1
      · exact h1.2.2.1
      · exact h1.2.2.2)
    have e : ∏ q ∈ ({3, 7, 31, 127} : Finset ℕ), β q = β 3 * β 7 * β 31 * β 127 := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_singleton]
      ring
    rwa [e] at h
  let T := L.filter (fun q => ¬q<8191)
  have member (q : ℕ) (h : q∈T.erase 8191) : q∈L ∧ 131071≤q := by
    obtain ⟨ne, mem⟩ := Finset.mem_erase.mp h
    obtain ⟨lq, low⟩ := Finset.mem_filter.mp mem
    refine ⟨lq,?_⟩
    obtain ⟨k,eq⟩ := hLm q lq
    by_contra! small
    have below : k<17 := by
      by_contra! big
      have := Nat.pow_le_pow_right (by decide : 0<2) big
      omega
    have lower : 13≤k := by
      by_contra! h
      have pw := Nat.pow_le_pow_right (by decide : 0<2) (show k≤12 by omega)
      omega
    have qval : 2^k-1=q := by omega
    have pk := (Nat.prime_of_pow_sub_one_prime (a:=2) (n:=k) (by omega) (qval ▸ hLp q lq)).2
    have valid : ∀ j:Fin 17, j.val.Prime → 13≤j.val → j.val=13 := by decide +kernel
    have keq : k=13 := valid ⟨k,below⟩ pk lower
    rw [keq] at eq
    omega
  have rest : ∏ q∈T.erase 8191, β q ≤ 32768/32767 := by
    have hle : ∏ q ∈ T.erase 8191, β q ≤
        ∏ q ∈ T.erase 8191, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_le_prod (fun q hq => (hLβ q (member q hq).1).1.le)
        (fun q hq => (hLβ q (member q hq).1).2)
    have htb := tail_bound _ _ 131071 rfl (by norm_num) (fun q hq => (member q hq).2)
      (fun q hq q' hq' hlt => by
        obtain ⟨k, hk⟩ := hLm q (member q hq).1
        obtain ⟨k', hk'⟩ := hLm q' (member q' hq').1
        have hkk : k < k' := by
          by_contra hcon
          have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have : 2 ^ (k + 1) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at this
        omega)
    refine hle.trans (htb.trans ?_)
    norm_num
  have htail : T.prod β ≤ (8192/8190)*(32768/32767) := by
    by_cases mem : 8191 ∈ T
    · have lq := (Finset.mem_filter.mp mem).1
      have cap : β 8191 ≤ 8192/8190 := (hLβ 8191 lq).2.trans (by norm_num)
      rw [←Finset.mul_prod_erase T β mem]
      exact mul_le_mul cap rest (Finset.prod_nonneg fun q hq => (hLβ q (member q hq).1).1.le) (by norm_num)
    · rw [Finset.erase_eq_of_notMem mem] at rest
      exact rest.trans (by norm_num)
  rw [← hsplit]
  refine mul_le_mul hsmall htail ?_ ?_
  · exact Finset.prod_nonneg fun q hq => (hLβ q (Finset.mem_filter.mp hq).1).1.le
  · obtain ⟨a, b, c, d⟩ := h1
    have h3 : (0 : ℚ) ≤ β 3 := by linarith
    have h7 : (0 : ℚ) ≤ β 7 := by linarith
    have h31 : (0 : ℚ) ≤ β 31 := by linarith
    have h127 : (0 : ℚ) ≤ β 127 := by linarith
    positivity


end SmoothMersenne
namespace TwoSmallDonors
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
private theorem master_gen {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N) (hK0 : 0 < K)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c) :
    ∃ L : Finset ℕ, L ⊆ P ∧ (∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) ∧
      (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ q ∈ L, β q := by
  obtain ⟨S1, -, S2, -, -, -, -, -⟩ := facts hP hK E
  obtain ⟨g, hg⟩ := exists_child N
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    S1 _ ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 ((hg p).2.2.1 h).2.2 p hp (hg p).1
  have hpath := path_bound g β P.card P rfl hpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact S2 _ hc.1 hc.2.1 hc.2.2 p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      by_cases hsp : β (g p) = (((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)
      · rw [hsp]
        have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (hB p hp).2 h0).trans
          (B_step hc.1.two_le (two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1))
      · exact h4 p hp (g p) h (hg p).1 (hg p).2.2.2 hsp)
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hEq : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
    have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
    have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
        2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) E
      push_cast at h
      exact h
    have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
      field_simp
    have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    rw [e]
    field_simp
    rw [pow_succ] at hcast
    linarith
  refine ⟨P.filter (fun q => g q ∉ P), Finset.filter_subset _ _, hleaf, ?_⟩
  have hfac : (0 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) :=
    mul_nonneg (by positivity) (div_nonneg (Nat.cast_nonneg _) hKq.le)
  calc (2 : ℚ) = (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) := hEq.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hpath hfac


private theorem nonmersenne_master {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀p∈P,p.Prime ∧ p≠2)
    (hK : ∀c : ℕ,c.Prime → c∣K → c∈N) (hK0 : 0<K)
    (E : (2^m+1)*K'*(∏p∈P,(p+1))=2^(m+1)*K*(∏p∈P,p))
    (hm : 16≤ m) (pN : ∀s∈N,s.Prime) (nt : 2∉N) (card : 2≤N.card) (large : ∀s∈N,N.card+3≤ s)
    (adm : ∏s∈N,((s:ℚ)+1)/((s:ℚ)-2-N.card) ≤ 2101/2097)
    (ratio : (K':ℚ)/K ≤ 1000001/1000000) (β : ℕ → ℚ)
    (hB : ∀p∈P,1+1/(p:ℚ)≤β p ∧ β p≤((p:ℚ)+1)/((p:ℚ)-1))
    (step : ∀p∈P,∀c∈P,c∣p+1 →
      (∀c' : ℕ,c'.Prime → c'≠2 → c'∉N → c'∣p+1 → c≤c') →
      β c ≠ ((c:ℚ)+1)/((c:ℚ)-1) → (1+1/(c:ℚ))*β p≤β c)
    (pos : 1≤β 3 ∧ 1≤β 7 ∧ 1≤β 31 ∧ 1≤β 127)
    (num : (65537/65536:ℚ)*(1000001/1000000)*((β 3*β 7*β 31*β 127)*
        ((8192/8190)*(32768/32767)))*(100077/100000)<2) : False := by
  classical
  obtain ⟨L,sub,leaf,mass⟩ := master_gen hP hK hK0 E β hB step
  let M := L.filter (fun p => ∃j : ℕ,p+1=2^j)
  let T := L.filter (fun p => ¬∃j : ℕ,p+1=2^j)
  have Lp (p : ℕ) (hp : p∈L) : p.Prime ∧ p≠2 := hP p (sub hp)
  have bp (p : ℕ) (hp : p∈L) : 0<β p := (show 0 < 1+1/(p:ℚ) by positivity).trans_le (hB p (sub hp)).1
  have Ms : M⊆L := Finset.filter_subset _ _
  have Ts : T⊆L := Finset.filter_subset _ _
  have hM := SmoothMersenne.mersenne_bound β M (fun p hp => (Lp p (Ms hp)).1)
    (fun _ hp => (Finset.mem_filter.mp hp).2) (fun p hp => ⟨bp p (Ms hp),(hB p (sub (Ms hp))).2⟩) pos
  have hT := SmoothTerminalMass.nonmersenne_leaves pN nt card large adm (fun p hp => Lp p (Ts hp))
    (fun _ hp => (Finset.mem_filter.mp hp).2) (fun p hp => leaf p (Ts hp))
  have hTb := (Finset.prod_le_prod (fun p hp => (bp p (Ts hp)).le) (fun p hp => (hB p (sub (Ts hp))).2)).trans hT
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun p => ∃j : ℕ,p+1=2^j) β
  change (∏p∈M,β p)*(∏p∈T,β p) = ∏p∈L,β p at hsplit
  have hpow : (65536:ℚ)≤2^m := (show (65536:ℚ)=2^16 by norm_num) ▸ pow_le_pow_right₀ (by norm_num) hm
  have hbin : (1+1/(2:ℚ)^m) ≤ 65537/65536 := by
    have := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<65536) hpow
    linarith
  have m0 := Finset.prod_nonneg (fun p hp => (bp p (Ms hp)).le)
  have t0 := Finset.prod_nonneg (fun p hp => (bp p (Ts hp)).le)
  rw [←hsplit,←mul_assoc] at mass
  have h1 := mul_le_mul hbin ratio (by positivity) (by norm_num : (0:ℚ)≤65537/65536)
  have h2 := mul_le_mul h1 hM m0 (by norm_num : (0:ℚ)≤65537/65536*(1000001/1000000))
  have h3 := mul_le_mul h2 hTb t0 (by have := hM.trans' m0; positivity)
  exact (not_lt_of_ge (mass.trans h3)) num

private theorem exclude_both {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hK0 : 0<K) (two : 2∉N) (card : 2≤N.card)
    (adm : ∏s∈N,((s:ℚ)+1)/((s:ℚ)-2-N.card) ≤ 2101/2097)
    (ratio : (K':ℚ)/K ≤1000001/1000000)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hm : 16 ≤ m)
    (hNb : ∀ z ∈ N, 2100 ≤ z) (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (h223 : 223∈P) (d223 : 223∣K') (h607 : 607 ∉ P) (h991 : 991 ∉ P) :
    False := by
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by
    have := hs 127 h (by norm_num)
    omega
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (5776 / 5774))) else
      if p = 5 then 6 / 5 * (20 / 19 * (5776 / 5774)) else
      if p = 19 then 20 / 19 * (5776 / 5774) else
      if p = 7 then 8 / 7 * (224 / 223) else
      if p = 31 then 32 / 31 * (3968 / 3966) else
      if p = 223 then 224 / 223 else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (5776 / 5774))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (5776 / 5774)) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (5776 / 5774) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (3968 / 3966) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 7 → c ≠ 31 → c ≠ 223 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e7 e31 e223 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e7, if_neg e31, if_neg e223, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19
    · subst e19; rw [b19]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num
    by_cases e223 : p = 223
    · subst e223; rw [b223]; norm_num
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e19 e7 e31 e223 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  refine nonmersenne_master hP hK hK0 E hm (fun s hs => (hN s hs).1) two card (fun s hs => (hN s hs).2.2) adm ratio β hB ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : p = 19 := T5 p hp hd
      rw [b5, b19]; norm_num
    by_cases e19 : c = 19
    · subst e19
      have hge : 5775 ≤ p := Q19f (hP p hp).1 hd
        (S4b 19 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun h => by have := hmin 3 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) h; omega)
        (fun c' h1 h2 hne h3 => if hcN : c' ∈ N then by have := hNb c' hcN; omega else by
          have hle := hmin c' h1 h2 hcN h3
          by_contra hcon
          have := hs c' (S1 c' h1 h2 hcN p hp h3) (by omega)
          omega)
        (fun h => by
          have := hs 37 (h ▸ hp) (by norm_num)
          omega)
        (fun h => by
          have := hs 151 (h ▸ hp) (by norm_num)
          omega)
        (fun h => h607 (h ▸ hp))
      rw [b19]
      exact step_ge (t := 5775) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      have uniq := S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 223 h223 hd (by norm_num)
      rw [uniq,b7,b223]; norm_num
    by_cases e31 : c = 31
    · subst e31
      have hge : 3967 ≤ p := R31f (hP p hp).1 hd
        (S4b 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun c' h1 h2 hne h3 => if hcN : c' ∈ N then by have := hNb c' hcN; omega else by
          have hle := hmin c' h1 h2 hcN h3
          by_contra hcon
          have := hs c' (S1 c' h1 h2 hcN p hp h3) (by omega)
          omega)
        (fun h => by
          have := hs 61 (h ▸ hp) (by norm_num)
          omega)
        (fun h => h991 (h ▸ hp))
      rw [b31]
      exact step_ge (t := 3967) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e223 : c = 223
    · subst e223; exact False.elim (S7 223 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) d223 p hp hd)
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    exact absurd (bd c e3 e5 e19 e7 e31 e223 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b3, b7, b31, b127]; norm_num


-- Small factor table from @Pixelstorm44, H4.R2 (PR #49588).
private theorem allow {q : ℕ} (hq : q ∈ ([2, 3, 5, 7, 19, 31, 223, 607, 991, 1213, 1783] : List ℕ)) (h3 : q ≠ 3) (h5 : q ≠ 5) (h7 : q ≠ 7) :
    q ∈ ([2, 19, 31, 223, 607, 991, 1213, 1783] : List ℕ) := by
  simpa [h3, h5, h7] using hq


-- The table is closed under multiplication by every available prime, up to 2100.
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private theorem smooth_of_factors {t : ℕ} (hpos : 0 < t) (hle : t ≤ 2100)
    (hf : ∀ q, q.Prime → q ∣ t → q ∈ ([2, 19, 31, 223, 607, 991, 1213, 1783] : List ℕ)) : t ∈ ([1, 2, 4, 8, 16, 19, 31, 32, 38, 62, 64, 76, 124, 128, 152, 223, 248, 256, 304, 361, 446, 496, 512, 589, 607, 608, 722, 892, 961, 991, 992, 1024, 1178, 1213, 1214, 1216, 1444, 1783, 1784, 1922, 1982, 1984, 2048] : List ℕ) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases h1 : t = 1
    · subst t; decide
    let q := t.minFac
    have qp : q.Prime := Nat.minFac_prime h1
    obtain ⟨b,hb⟩ := Nat.minFac_dvd t
    change t = q*b at hb
    have bp : 0 < b := by by_contra! h; simp [show b = 0 by omega] at hb; clear * - hb hpos; omega
    have bl : b < t := hb ▸ (by simpa using Nat.mul_lt_mul_of_pos_right qp.one_lt bp)
    have bd : b ∣ t := hb ▸ dvd_mul_left b q
    have qm := hf q qp (hb ▸ dvd_mul_right q b)
    have bm := ih b bl bp (bl.le.trans hle) (fun r rp rd => hf r rp (rd.trans bd))
    have table : ∀ r ∈ ([2, 19, 31, 223, 607, 991, 1213, 1783] : List ℕ), ∀ u ∈ ([1, 2, 4, 8, 16, 19, 31, 32, 38, 62, 64, 76, 124, 128, 152, 223, 248, 256, 304, 361, 446, 496, 512, 589, 607, 608, 722, 892, 961, 991, 992, 1024, 1178, 1213, 1214, 1216, 1444, 1783, 1784, 1922, 1982, 1984, 2048] : List ℕ), r*u ≤ 2100 → r*u ∈ ([1, 2, 4, 8, 16, 19, 31, 32, 38, 62, 64, 76, 124, 128, 152, 223, 248, 256, 304, 361, 446, 496, 512, 589, 607, 608, 722, 892, 961, 991, 992, 1024, 1178, 1213, 1214, 1216, 1444, 1783, 1784, 1922, 1982, 1984, 2048] : List ℕ) := by decide
    exact hb ▸ table q qm b bm (hb ▸ hle)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private theorem small_table {p : ℕ} (hl : 152 ≤ p) (hh : p < 2100)
    (hf : ∀ q, q.Prime → q ∣ p+1 → q ∈ ([2, 19, 31, 223, 607, 991, 1213, 1783] : List ℕ)) (hp : p.Prime) : p ∈ ([2, 3, 5, 7, 19, 31, 223, 607, 991, 1213, 1783] : List ℕ) := by
  have tbl : ∀ t ∈ ([1, 2, 4, 8, 16, 19, 31, 32, 38, 62, 64, 76, 124, 128, 152, 223, 248, 256, 304, 361, 446, 496, 512, 589, 607, 608, 722, 892, 961, 991, 992, 1024, 1178, 1213, 1214, 1216, 1444, 1783, 1784, 1922, 1982, 1984, 2048] : List ℕ), 152 ≤ t-1 → (t-1).Prime → t-1 ∈ ([2, 3, 5, 7, 19, 31, 223, 607, 991, 1213, 1783] : List ℕ) := by
    intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  have h := tbl (p+1) (smooth_of_factors (by omega) (by clear * - hh; omega) hf)
  simpa using h (by simpa using hl) (by simpa using hp)

private theorem small_factors {n : ℕ}
    (hs : ∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31)
    (step : ∀ p, p.Prime → p ∣ n → 152 ≤ p → p < 2100 → p ≠ 223 →
      ∀ q, q.Prime → q ≠ 2 → q ∣ p+1 → q ∣ n ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ≠ 7) :
    ∀ p, p.Prime → p ∣ n → p < 2100 → p ∈ ([2, 3, 5, 7, 19, 31, 223, 607, 991, 1213, 1783] : List ℕ) := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp hpn hlt
    by_cases low : p < 152
    · rcases hs p hp hpn low with h|h|h|h|h|h <;> subst p <;> decide
    by_cases fix : p = 223
    · subst p; decide
    apply small_table (Nat.le_of_not_gt low) hlt _ hp
    intro q hq hd
    by_cases two : q = 2
    · subst q; decide
    obtain ⟨qn,q3,q5,q7⟩ := step p hp hpn (by clear * - low; omega) hlt fix q hq two hd
    have po := Nat.odd_iff.mp (hp.odd_of_ne_two (by clear * - low; omega))
    have qo := Nat.odd_iff.mp (hq.odd_of_ne_two two)
    have qle := Nat.le_of_dvd (Nat.succ_pos p) hd
    have qne : q ≠ p := by
      rintro rfl
      have h1 := (Nat.dvd_add_right (dvd_refl q)).mp hd
      exact (Nat.not_le_of_gt hq.one_lt) (Nat.le_of_dvd (by decide : 0 < 1) h1)
    have l : q < p := by clear * - po qo qle qne; omega
    exact allow (ih q l hq qn (l.trans hlt)) q3 q5 q7

set_option maxRecDepth 8000 in
set_option maxHeartbeats 900000 in
private theorem forced_small {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (S : Finset ℕ) (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (ha : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hb : ∏ z ∈ S, (((z : ℚ)+1)/((z:ℚ)-2-S.card)) ≤ 2101/2097)
    (hm : 16 ≤ padicValNat 2 n) (h3 : 3∣n) (h5 : 5∣n) (h7 : 7∣n) (h19 : 19∣n) (h31 : 31∣n)
    (hlo : ∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31)
    (h223 : 223 ∣ n) (outside : ∃ z ∈ S, z%3=2)
    (special : ∃ p ∈ S, 223 ∣ p^(n.factorization p)+1 ∧ p%3=1) :
    (607 ∣ n ∧ ∀ q : ℕ, q.Prime → q∣n → q<2100 → q∈([2,3,5,7,19,31,223,607]:List ℕ)) ∨
    (991 ∣ n ∧ ∀ q : ℕ, q.Prime → q∣n → q<2100 → q∈([2,3,5,7,19,31,223,991]:List ℕ)) := by
  classical
  obtain ⟨z, zS, zmod⟩ := outside
  obtain ⟨p, pS, p223, pmod⟩ := special
  have card : 2 ≤ S.card := Finset.one_lt_card.mpr ⟨p,pS,z,zS,fun e => by subst e; clear * - pmod zmod; omega⟩
  have nz := hn.2.ne'
  have hN : ∀ t ∈ S, t.Prime ∧ 128 ≤ t ∧ S.card+3 ≤ t :=
    fun t ht => ⟨((hS t).mp ht).1,ha t ht⟩
  have big := adm_ge_2100 hN hb
  let P := (n.primeFactors.erase 2).filter (fun t => t ∉ S)
  let K := ∏ t ∈ S, t^n.factorization t
  let K' := ∏ t ∈ S, (1+t^n.factorization t)
  have mem {t : ℕ} : t∈P ↔ t.Prime ∧ t≠2 ∧ t∣n ∧ t∉S := by
    simp only [P, Finset.mem_filter, Finset.mem_erase, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨t2,tp,td,_⟩,ts⟩
      exact ⟨tp,t2,td,ts⟩
    · rintro ⟨tp,t2,td,ts⟩
      exact ⟨⟨t2,tp,td,nz⟩,ts⟩
  have hP : ∀ t ∈ P, t.Prime ∧ t≠2 := fun t ht => ⟨(mem.mp ht).1,(mem.mp ht).2.1⟩
  have hsimple : ∀ t ∈ n.primeFactors, t≠2 → t∉S → n.factorization t=1 := by
    intro t ht t2 tS
    have tp := Nat.prime_of_mem_primeFactors ht
    have hp := tp.factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors ht)
    have hnot : ¬2 ≤ n.factorization t := fun h => tS ((hS t).mpr
      ⟨tp,t2,(tp.pow_dvd_iff_le_factorization nz).mpr h⟩)
    clear * - hp hnot
    omega
  have eqS : (n.primeFactors.erase 2).filter (fun t => t∈S)=S := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_erase, Nat.mem_primeFactors]
    constructor
    · exact And.right
    · intro ht
      obtain ⟨tp,t2,tsq⟩ := (hS t).mp ht
      exact ⟨⟨t2,tp,(dvd_pow_self t two_ne_zero).trans tsq,nz⟩,ht⟩
  have h2 : 2∣n := dvd_of_one_le_padicValNat (by clear * - hm; omega)
  have E := kernel_balance (N:=S) hn h2 hsimple
  rw [eqS,Nat.factorization_def _ Nat.prime_two] at E
  change (2^padicValNat 2 n+1)*K'*(∏ q ∈ P, (q+1)) =
    2^(padicValNat 2 n+1)*K*(∏ q ∈ P,q) at E
  have hK : ∀ t : ℕ, t.Prime → t∣K → t∈S := by
    intro t tp td
    obtain ⟨s,hs,ds⟩ := (tp.prime.dvd_finsetProd_iff _).mp td
    have e := (Nat.prime_dvd_prime_iff_eq tp ((hN s hs).1)).mp (tp.dvd_of_dvd_pow ds)
    rwa [e]
  have hK0 : 0<K := Finset.prod_pos (fun t ht => pow_pos ((hN t ht).1.pos) _)
  have ratio := SmoothTerminalMass.repeated_ratio (e:=fun t=>n.factorization t)
    card big (fun t ht=>(ha t ht).2)
    (fun t ht=>(((hN t ht).1).pow_dvd_iff_le_factorization nz).mp ((hS t).mp ht).2.2) hb
  have d223 : 223∣K' := (by simpa only [Nat.add_comm 1] using p223 :
    223∣1+p^n.factorization p).trans (Finset.dvd_prod_of_mem _ pS)
  have addSmall {q : ℕ} (qp : q.Prime) (q2 : q≠2) (ql : q<2100) (qd : q∣n) : q∈P :=
    mem.mpr ⟨qp,q2,qd,big_notMem big ql⟩
  have in3 : 3∈P := addSmall (by norm_num) (by norm_num) (by norm_num) h3
  have in5 : 5∈P := addSmall (by norm_num) (by norm_num) (by norm_num) h5
  have in7 : 7∈P := addSmall (by norm_num) (by norm_num) (by norm_num) h7
  have in19 : 19∈P := addSmall (by norm_num) (by norm_num) (by norm_num) h19
  have in31 : 31∈P := addSmall (by norm_num) (by norm_num) (by norm_num) h31
  have in223 : 223∈P := addSmall (by norm_num) (by norm_num) (by norm_num) h223
  obtain ⟨source,_,uniq,_,_,_,_,external⟩ := facts hP hK E
  have table := small_factors hlo (by
    intro t tp td tl th t223 q qp q2 qd
    have qt := Nat.le_of_dvd (Nat.succ_pos t) qd
    have qsmall : q<2100 := by
      have neq : q≠2100 := fun e => by subst q; norm_num at qp
      clear * - qt th neq
      omega
    have tP := addSmall tp (by clear * - tl; omega) th td
    have qP := source q qp q2 (big_notMem big qsmall) t tP qd
    refine ⟨(mem.mp qP).2.2.1, ?_, ?_, ?_⟩
    · rintro rfl
      have := uniq 3 (by norm_num) (by norm_num) (big_notMem big (by norm_num)) t tP 5 in5 qd (by norm_num)
      clear * - this tl
      omega
    · rintro rfl
      have := uniq 5 (by norm_num) (by norm_num) (big_notMem big (by norm_num)) t tP 19 in19 qd (by norm_num)
      clear * - this tl
      omega
    · rintro rfl
      exact t223 (uniq 7 (by norm_num) (by norm_num) (big_notMem big (by norm_num)) t tP 223 in223 qd (by norm_num)))
  have kLe : K≤K' := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun i hi => by simp : ∀ i∈S, i^n.factorization i ≤ 1+i^n.factorization i)
  have sub : ({3,5,7,19,31,223}:Finset ℕ) ⊆ P := by
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨in3,in5,in7,in19,in31,in223⟩
  have incompat {q : ℕ} (qd : q ∣ n) (qcases : q=991 ∨ q=1213) (h607 : 607∣n) : False := by
    have inside : 607∈P := addSmall (by norm_num) (by norm_num) (by norm_num) h607
    have qP : q∈P := addSmall (by rcases qcases with rfl|rfl <;> norm_num)
      (by rcases qcases with rfl|rfl <;> norm_num) (by rcases qcases with rfl|rfl <;> norm_num) qd
    have full := Finset.insert_subset qP (Finset.insert_subset inside sub)
    have no := S_abund hP hK0 kLe E full
    rcases qcases with rfl|rfl <;> revert no <;> decide
  have no1213 : ¬1213∣n := by
    intro hd
    have h := addSmall (by norm_num) (by norm_num) (by norm_num) hd
    have small := source 607 (by norm_num) (by norm_num) (big_notMem big (by norm_num)) 1213 h (by norm_num)
    exact incompat hd (Or.inr rfl) (mem.mp small).2.2.1
  have no1783 : ¬1783∣n := fun hd =>
    external 223 (by norm_num) (by norm_num) (big_notMem big (by norm_num)) d223 1783
      (addSmall (by norm_num) (by norm_num) (by norm_num) hd) (by norm_num)
  have split : 607 ∣ n ∨ 991 ∣ n := by
    by_contra! absent
    refine exclude_both hP hN hK hK0 (big_notMem big (by norm_num)) card hb ratio E hm big
      (fun q hq hd => uniq 3 (by decide) (by decide) (big_notMem big (by decide))
        q hq 5 in5 hd (by decide))
      (fun q hq hd => uniq 5 (by decide) (by decide) (big_notMem big (by decide))
        q hq 19 in19 hd (by decide))
      ?_ in223 d223
      (fun h => absent.1 (mem.mp h).2.2.1) (fun h => absent.2 (mem.mp h).2.2.1)
    intro q hq ql
    exact (hlo q (mem.mp hq).1 (mem.mp hq).2.2.1 ql).resolve_left (mem.mp hq).2.1
  rcases split with h607|h991
  · refine Or.inl ⟨h607,?_⟩
    intro q qp qd ql
    have rul := table q qp qd ql
    have no991 : ¬991∣n := fun hd => incompat hd (Or.inl rfl) h607
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rul ⊢
    rcases rul with e|e|e|e|e|e|e|e|e|e|e <;> subst q <;> first | decide | contradiction
  · refine Or.inr ⟨h991,?_⟩
    intro q qp qd ql
    have rul := table q qp qd ql
    have no607 : ¬607∣n := incompat h991 (Or.inl rfl)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rul ⊢
    rcases rul with e|e|e|e|e|e|e|e|e|e|e <;> subst q <;> first | decide | contradiction

end TwoSmallDonors

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2.H4 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hns S hS ha hb h4 h3 h5 h7 h19 hres h16 h64 h31 hlo h223 special
  have hN : ∀ t ∈ S, t.Prime ∧ 128 ≤ t ∧ S.card+3 ≤ t :=
    fun t ht => ⟨((hS t).mp ht).1,ha t ht⟩
  have no3 : 3 ∉ S := fun hs => by have h := (ha 3 hs).1; clear * - h; omega
  have three : n.factorization 3 = 1 := by
    have pos := Nat.prime_three.factorization_pos_of_dvd hn.2.ne' h3
    have low : ¬2 ≤ n.factorization 3 := fun high => no3 ((hS 3).mpr
      ⟨Nat.prime_three,by decide,(Nat.prime_three.pow_dvd_iff_le_factorization hn.2.ne').mpr high⟩)
    clear * - pos low
    omega
  have in3 := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3,hn.2.ne'⟩
  have dv := Finset.dvd_prod_of_mem (fun q : ℕ => 1+q^n.factorization q) in3
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn, three] at dv
  have two : 2 ∣ n := by norm_num at dv; clear * - dv; omega
  have pos := Nat.prime_two.factorization_pos_of_dvd hn.2.ne' two
  rw [Nat.factorization_def _ Nat.prime_two] at pos
  have hm := Nat.le_of_dvd pos h16
  obtain ⟨z,zS,_,z3⟩ := (hres S subset_rfl hN hb).1
  have specialCopy := special
  obtain ⟨p,⟨pm,d223,_,_⟩,pbig,pmod,plinear,_,_⟩ := special
  have pp := Nat.prime_of_mem_primeFactors pm
  have pos := pp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors pm)
  have pexp : 2 ≤ n.factorization p := by
    by_contra! short
    have one : n.factorization p = 1 := by clear * - pos short; omega
    exact plinear (by simpa [one] using d223)
  have pS := (hS p).mpr ⟨pp,by clear * - pbig; omega,(pp.pow_dvd_iff_le_factorization hn.2.ne').mpr pexp⟩
  rcases TwoSmallDonors.forced_small hn S hS ha hb hm h3 h5 h7 h19 h31 hlo h223 ⟨z,zS,z3⟩
    ⟨p,pS,d223,pmod⟩ with ⟨h607,list⟩|⟨h991,list⟩
  · exact (hA n hn hns S hS ha hb h4 h3 h5 h7 h19 hres h16 h64 h31 hlo h223 specialCopy h607 list).trans
      (le_max_left A B)
  · exact (hB n hn hns S hS ha hb h4 h3 h5 h7 h19 hres h16 h64 h31 hlo h223 specialCopy h991 list).trans
      (le_max_right A B)

end Proof

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2_H4_R3
