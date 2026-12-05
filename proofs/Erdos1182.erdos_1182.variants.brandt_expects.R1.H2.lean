import OMAReductions.R_Erdos1182_erdos_1182_variants_brandt_expects_R1
import Mathlib

/-!
# A six-edge-per-vertex upper bound for triangle goodness

The graph consists of a star and five permutations. The neighbors of the center
in the complement of a five-cycle blow-up can occupy three classes. Two of
these classes are anticomplete. A weighted count of ternary words rules this
out for at least one choice of the permutations.
-/

open Finset
open scoped BigOperators Classical

namespace BrandtUpper

private noncomputable def count {V : Type*} [Fintype V] [DecidableEq V] {I : Type*} [DecidableEq I]
    (f : V → I) (i : I) : ℕ := (univ.filter fun v => f v = i).card

private noncomputable def words {V : Type*} [Fintype V] [DecidableEq V] (k : Fin 3 → ℕ) :
    Finset (V → Fin 3) := univ.filter fun f => count f = k

private noncomputable def fiber {V : Type*} [Fintype V] [DecidableEq V] (f g : V → Fin 3) :
    Finset (Equiv.Perm V) := univ.filter fun p => f ∘ p = g

private lemma count_reindex {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] {I : Type*} [DecidableEq I]
    (f : W → I) (p : V ≃ W) : count (f ∘ p) = count f := by
  funext i
  classical
  unfold count
  exact Finset.card_bij' (fun a _ => p a) (fun b _ => p.symm b)
    (by simp) (by simp) (by simp) (by simp)

private lemma count_eq_type {V : Type*} [Fintype V] [DecidableEq V] {I : Type*} [DecidableEq I]
    (f : V → I) (i : I) : count f i = Fintype.card {v // f v = i} := by
  classical
  simp [count, Fintype.card_subtype]

private lemma exists_perm {V : Type*} [Fintype V] [DecidableEq V] (f g : V → Fin 3)
    (h : count f = count g) : ∃ e : Equiv.Perm V, f ∘ e = g := by
  classical
  let t (i : Fin 3) : {v // g v = i} ≃ {v // f v = i} :=
    Fintype.equivOfCardEq ((count_eq_type g i).symm.trans ((congrFun h.symm i).trans (count_eq_type f i)))
  let e := (Equiv.sigmaFiberEquiv g).symm.trans
    ((Equiv.sigmaCongrRight t).trans (Equiv.sigmaFiberEquiv f))
  exact ⟨e, funext fun v => (t (g v) ⟨v,rfl⟩).property⟩

private lemma fiber_const {V : Type*} [Fintype V] [DecidableEq V] (f g : V → Fin 3)
    (h : count f = count g) : (fiber f g).card = (fiber f f).card := by
  classical
  obtain ⟨e,he⟩ := exists_perm f g h
  apply Finset.card_bij' (fun p _ => e.symm.trans p) (fun p _ => e.trans p)
  · intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    apply Finset.mem_filter.mpr
    refine ⟨mem_univ _, funext fun x => ?_⟩
    change f (p (e.symm x)) = f x
    calc
      _ = g (e.symm x) := congrFun hp' _
      _ = f x := by simpa using (congrFun he (e.symm x)).symm
  · intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    apply Finset.mem_filter.mpr
    refine ⟨mem_univ _, funext fun x => ?_⟩
    exact (congrFun hp' (e x)).trans (congrFun he x)
  · intro p hp; ext x; simp
  · intro p hp; ext x; simp

private lemma fiber_total {V : Type*} [Fintype V] [DecidableEq V] (f : V → Fin 3) :
    Fintype.card (Equiv.Perm V) = (words (V := V) (count f)).card * (fiber f f).card := by
  classical
  let Q := words (V := V) (count f)
  have partition := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Equiv.Perm V)))
    (t := Q) (f := fun p : Equiv.Perm V => f ∘ p) (fun p _ => by
      exact mem_filter.mpr ⟨mem_univ _,count_reindex f p⟩)
  rw [card_univ] at partition
  calc
    _ = ∑ g ∈ Q, (fiber f g).card := partition
    _ = ∑ _g ∈ Q, (fiber f f).card := by
      apply sum_congr rfl
      intro g hg
      exact fiber_const f g (mem_filter.mp hg).2.symm
    _ = _ := by simp [Q]

private def compatible (i j : Fin 3) : Prop :=
  ¬ (i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0)

private def weight : Fin 3 → ℕ := ![17, 27, 20]
private def rowSum : Fin 3 → ℕ := ![37, 47, 64]

private lemma row_sum (i : Fin 3) :
    (∑ j : Fin 3, if compatible i j then weight j else 0) = rowSum i := by
  have d01 : (2 : Fin 3) ≠ 1 := by decide
  have d00 : (2 : Fin 3) ≠ 0 := by decide
  fin_cases i <;> norm_num [Fin.sum_univ_three,compatible,weight,rowSum,d01,d00,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]

private lemma prod_profile {V : Type*} [Fintype V] [DecidableEq V] (f : V → Fin 3) (w : Fin 3 → ℕ) :
    ∏ v, w (f v) = ∏ i, w i ^ count f i := by
  classical
  have h := Finset.prod_fiberwise_of_maps_to (s := (univ : Finset V))
    (t := (univ : Finset (Fin 3))) (g := f) (fun _ _ => mem_univ _) (fun v => w (f v))
  rw [← h]
  apply prod_congr rfl
  intro i _
  calc
    _ = ∏ _v ∈ (univ.filter fun v => f v = i), w i := by
      apply prod_congr rfl
      intro v hv
      rw [(mem_filter.mp hv).2]
    _ = _ := by simp [count]

private noncomputable def hits {V : Type*} [Fintype V] [DecidableEq V] (f : V → Fin 3) :=
  (words (V := V) (count f)).filter fun g => ∀ v, compatible (f v) (g v)

private lemma weighted_hits {V : Type*} [Fintype V] [DecidableEq V] (f : V → Fin 3) :
    (hits f).card * (∏ i, weight i ^ count f i) ≤ ∏ i, rowSum i ^ count f i := by
  classical
  let term (v : V) (j : Fin 3) := if compatible (f v) j then weight j else 0
  calc
    _ = ∑ _g ∈ hits f, ∏ i, weight i ^ count f i := by simp
    _ = ∑ g ∈ hits f, ∏ v, term v (g v) := by
      apply sum_congr rfl
      intro g hg
      obtain ⟨hc,ha⟩ := mem_filter.mp hg
      have hcount : count g = count f := (mem_filter.mp hc).2
      rw [← hcount, ← prod_profile g weight]
      apply prod_congr rfl
      intro v _
      simp [term,ha v]
    _ ≤ ∑ g : V → Fin 3, ∏ v, term v (g v) :=
      sum_le_sum_of_subset (subset_univ _)
    _ = ∏ v, ∑ j, term v j := (Fintype.prod_sum ..).symm
    _ = ∏ v, rowSum (f v) := prod_congr rfl fun v _ => row_sum _
    _ = _ := prod_profile _ _

private noncomputable def stableEquiv {V : Type*} [Fintype V] [DecidableEq V] (f : V → Fin 3) :
    {p : Equiv.Perm V // f ∘ p = f} ≃ (∀ i : Fin 3, Equiv.Perm {v // f v = i}) where
  toFun p i := {
    toFun := fun v => ⟨p.val v, (congrFun p.property v).trans v.property⟩
    invFun := fun v => ⟨p.val.symm v, by
      have h := congrFun p.property (p.val.symm v)
      change f (p.val (p.val.symm v)) = f (p.val.symm v) at h
      simpa using h.symm.trans (by simpa using v.property)⟩
    left_inv := by intro v; ext; simp
    right_inv := by intro v; ext; simp }
  invFun e :=
    ⟨(Equiv.sigmaFiberEquiv f).symm.trans
      ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv f)),
      funext fun v => (e (f v) ⟨v,rfl⟩).property⟩
  left_inv p := by apply Subtype.ext; ext v; rfl
  right_inv e := by
    funext i
    apply Equiv.ext
    rintro ⟨v,hv⟩
    subst i
    rfl

private lemma fiber_factorial {V : Type*} [Fintype V] [DecidableEq V] (f : V → Fin 3) :
    (fiber f f).card = ∏ i, (count f i).factorial := by
  classical
  calc
    _ = Fintype.card {p : Equiv.Perm V // f ∘ p = f} := by simp [fiber, Fintype.card_subtype]
    _ = _ := by
      rw [Fintype.card_congr (stableEquiv f), Fintype.card_pi]
      apply Finset.prod_congr rfl
      intro i _
      exact (Fintype.card_perm).trans (congrArg Nat.factorial (count_eq_type f i).symm)

private def baseLabels (a b c : ℕ) : (Fin a ⊕ (Fin b ⊕ Fin c)) → Fin 3
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

private lemma count_indicator {V : Type*} [Fintype V] [DecidableEq V] (f : V → Fin 3) (i : Fin 3) :
    count f i = ∑ v, if f v = i then 1 else 0 := by
  classical
  simp [count]

private lemma card_words_factorial (a b c : ℕ) :
    (words (V := Fin (a+b+c)) ![a,b,c]).card * (a.factorial*b.factorial*c.factorial)
      = (a+b+c).factorial := by
  classical
  let e : Fin (a+b+c) ≃ (Fin a ⊕ (Fin b ⊕ Fin c)) := Fintype.equivOfCardEq (by simp; omega)
  let f := baseLabels a b c ∘ e
  have base : count (baseLabels a b c) = ![a,b,c] := by
    funext i
    rw [count_indicator]
    fin_cases i <;> simp [Fintype.sum_sum_type,baseLabels]
  have hc : count f = ![a,b,c] := (count_reindex ..).trans base
  have h := fiber_total f
  rw [fiber_factorial, hc,Fintype.card_perm,Fintype.card_fin] at h
  symm
  simpa [Fin.prod_univ_three,mul_assoc] using h

private def low : Fin 3 → ℕ := ![3992,8004,8004]
private def high : Fin 3 → ℕ := ![5998,5998,8004]
private def profile (t h : ℕ) (i : Fin 3) := high i * h + low i * (t-h)
private def powerWeight (w k : Fin 3 → ℕ) := ∏ i, w i ^ k i
private noncomputable def baseCard (k : Fin 3 → ℕ) := (words (V := Fin 20000) k).card


private lemma lift_block {R W B F N : ℕ} (h : B*F=N) (hp : 0<F)
    (hb : 2*R^5*F^4 ≤ W^5*N^4) : 2*R^5 ≤ W^5*B^4 := by
  refine Nat.le_of_mul_le_mul_right (c := F^4) ?_ (pow_pos hp _)
  simpa only [← h,mul_pow,Nat.mul_assoc] using hb


set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private lemma block_bound (k : Fin 3 → ℕ) (hk : k = low ∨ k = high) :
    2 * powerWeight rowSum k ^ 5 ≤ powerWeight weight k ^ 5 * baseCard k ^ 4 := by
  rcases hk with rfl | rfl
  · let F := (3992).factorial * (8004).factorial * (8004).factorial
    have hp : 0 < F := Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)
    have hh := card_words_factorial 3992 8004 8004
    rw [show 3992+8004+8004 = 20000 by decide] at hh
    have h : baseCard low * F = Nat.factorial 20000 := hh
    exact lift_block (R := powerWeight rowSum low) (W := powerWeight weight low)
      (B := baseCard low) (F := F) (N := Nat.factorial 20000) h hp (by
        simp only [F, powerWeight, Fin.prod_univ_three]
        change 2 * (37^3992 * 47^8004 * 64^8004 : ℕ)^5 *
          ((3992).factorial * (8004).factorial * (8004).factorial)^4 ≤
          (17^3992 * 27^8004 * 20^8004 : ℕ)^5 * (20000).factorial^4
        decide +kernel)
  · let F := (5998).factorial * (5998).factorial * (8004).factorial
    have hp : 0 < F := Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)
    have hh := card_words_factorial 5998 5998 8004
    rw [show 5998+5998+8004 = 20000 by decide] at hh
    have h : baseCard high * F = Nat.factorial 20000 := hh
    exact lift_block (R := powerWeight rowSum high) (W := powerWeight weight high)
      (B := baseCard high) (F := F) (N := Nat.factorial 20000) h hp (by
        simp only [F, powerWeight, Fin.prod_univ_three]
        change 2 * (37^5998 * 47^5998 * 64^8004 : ℕ)^5 *
          ((5998).factorial * (5998).factorial * (8004).factorial)^4 ≤
          (17^5998 * 27^5998 * 20^8004 : ℕ)^5 * (20000).factorial^4
        decide +kernel)

private lemma prod_by_membership {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : Finset ι) (x y : ℕ) :
    (∏ i, if i ∈ J then x else y) = x ^ J.card * y ^ (Fintype.card ι-J.card) := by
  classical
  rw [Finset.prod_ite]
  simp [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.subset_univ _)]

private lemma sum_by_membership {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : Finset ι) (x y : ℕ) :
    (∑ i, if i ∈ J then x else y) = x * J.card + y * (Fintype.card ι-J.card) := by
  classical
  rw [Finset.sum_ite]
  simp [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.subset_univ _), Nat.mul_comm]

private abbrev Vertices (t : ℕ) := Fin t × Fin 20000

private lemma count_uncurry {I V : Type*} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] (F : I → V → Fin 3)
    (i : Fin 3) : count (Function.uncurry F) i = ∑ j, count (F j) i := by
  simp_rw [count_indicator]
  rw [Fintype.sum_prod_type]
  rfl

private lemma profile_of_mem {V : Type*} [Fintype V] [DecidableEq V]
    (k : Fin 3 → ℕ) (f : V → Fin 3) (hf : f ∈ words k) : count f = k :=
  (mem_filter.mp hf).2

set_option maxRecDepth 10000 in
private lemma mixed_card_general {V : Type*} [Fintype V] [DecidableEq V] (t h : ℕ) (hh : h ≤ t) :
    (words (V := V) high).card ^ h * (words (V := V) low).card ^ (t-h) ≤
      (words (V := Fin t × V) (profile t h)).card := by
  classical
  obtain ⟨J,_,hJ⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin t)))
    (show h ≤ univ.card by simpa using hh)
  let K (j : Fin t) := if j ∈ J then high else low
  let D := Fintype.piFinset fun j => words (V := V) (K j)
  have hD : D.card = (words (V := V) high).card ^ h * (words (V := V) low).card ^ (t-h) := by
    dsimp only [D]
    rw [Fintype.card_piFinset]
    simp only [K,apply_ite (fun k => (words (V := V) k).card),
      prod_by_membership, hJ, Fintype.card_fin]
  rw [← hD]
  apply Finset.card_le_card_of_injOn (f := Function.uncurry)
  · intro F hF
    apply mem_filter.mpr
    refine ⟨mem_univ _, funext fun i => ?_⟩
    rw [count_uncurry]
    have hblocks : ∀ j : Fin t, F j ∈ words (V := V) (K j) :=
      (Fintype.mem_piFinset (t := fun j : Fin t => words (V := V) (K j))
        (f := F)).mp hF
    have hf (j : Fin t) : count (F j) = K j := profile_of_mem (K j) (F j) (hblocks j)
    simp_rw [hf]
    simp only [K,ite_apply,sum_by_membership,hJ,Fintype.card_fin,profile]
  · intro F _ G _ he
    funext j x
    exact congrFun he (j,x)

private lemma mixed_card (t h : ℕ) (hh : h ≤ t) :
    baseCard high ^ h * baseCard low ^ (t-h) ≤
      (words (V := Vertices t) (profile t h)).card :=
  mixed_card_general (V := Fin 20000) t h hh

private lemma power_mix (w : Fin 3 → ℕ) (t h : ℕ) :
    powerWeight w (profile t h) =
      powerWeight w high ^ h * powerWeight w low ^ (t-h) := by
  simp only [powerWeight,profile,pow_add,pow_mul,Finset.prod_mul_distrib,Finset.prod_pow]

private lemma mixed_bound (t h : ℕ) (hh : h ≤ t) :
    2^t * powerWeight rowSum (profile t h)^5 ≤
    powerWeight weight (profile t h)^5 * (words (V := Vertices t) (profile t h)).card^4 := by
  have hi := Nat.pow_le_pow_left (block_bound high (Or.inr rfl)) h
  have lo := Nat.pow_le_pow_left (block_bound low (Or.inl rfl)) (t-h)
  have hsum : 2^t = (2:ℕ)^h * 2^(t-h) := by rw [← pow_add]; congr 1; omega
  rw [hsum, power_mix, power_mix]
  calc
    _ = (2 * powerWeight rowSum high ^ 5)^h * (2 * powerWeight rowSum low ^ 5)^(t-h) := by
      simp only [mul_pow,← pow_mul]
      rw [Nat.mul_comm h 5, Nat.mul_comm (t-h) 5]
      ring
    _ ≤ _ := Nat.mul_le_mul hi lo
    _ = (powerWeight weight high ^ h * powerWeight weight low ^ (t-h))^5 *
        (baseCard high^h * baseCard low^(t-h))^4 := by
      simp only [mul_pow,← pow_mul]
      rw [Nat.mul_comm h 5, Nat.mul_comm (t-h) 5, Nat.mul_comm h 4, Nat.mul_comm (t-h) 4]
      ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (mixed_card t h hh) 4)

private noncomputable def misses {V : Type*} [Fintype V] [DecidableEq V] (f : V → Fin 3) :=
  univ.filter fun p : Equiv.Perm V => ∀ v, compatible (f v) (f (p v))

private lemma misses_card {V : Type*} [Fintype V] [DecidableEq V] (f : V → Fin 3) :
    (misses f).card = (hits f).card * (fiber f f).card := by
  classical
  have partition := Finset.card_eq_sum_card_fiberwise (s := misses f)
    (t := hits f) (f := fun p : Equiv.Perm V => f ∘ p) (fun p hp => by
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,count_reindex f p⟩,(mem_filter.mp hp).2⟩)
  calc
    _ = _ := partition
    _ = ∑ _g ∈ hits f, (fiber f f).card := by
      apply sum_congr rfl
      intro g hg
      have facts := (mem_filter.mp hg)
      have eqset : ((misses f).filter fun p : Equiv.Perm V => f ∘ p = g) = fiber f g := by
        ext p
        simp only [fiber,misses,mem_filter,mem_univ,true_and,and_iff_right_iff_imp]
        intro he v
        exact (congrArg (compatible (f v)) (congrFun he v)).mpr (facts.2 v)
      rw [eqset]
      exact fiber_const f g (mem_filter.mp facts.1).2.symm
    _ = _ := by simp

private noncomputable def avoidTuples {V : Type*} [Fintype V] [DecidableEq V] (f : V → Fin 3) :=
  Fintype.piFinset fun _ : Fin 5 => misses f

private lemma profile_budget {t h : ℕ} (hh : h ≤ t) (f : Vertices t → Fin 3)
    (hf : count f = profile t h) :
    2^t * (words (V := Vertices t) (profile t h)).card * (avoidTuples f).card ≤
      (Fintype.card (Equiv.Perm (Vertices t)))^5 := by
  classical
  let B := (words (V := Vertices t) (profile t h)).card
  let F := (fiber f f).card
  let H := (hits f).card
  let W := powerWeight weight (profile t h)
  let R := powerWeight rowSum (profile t h)
  have hW : 0 < W := Finset.prod_pos fun i _ => pow_pos
    (show 0 < weight i by fin_cases i <;> decide) _
  have hweight : H * W ≤ R := by simpa [W,R,H,powerWeight,hf] using weighted_hits f
  have hblock : 2^t * R^5 ≤ W^5 * B^4 := mixed_bound t h hh
  have ht : Fintype.card (Equiv.Perm (Vertices t)) = B * F := by simpa [B,F,hf] using fiber_total f
  have hm : (avoidTuples f).card = (H*F)^5 := by simp [avoidTuples,misses_card,H,F]
  rw [ht,hm]
  change 2^t * B * (H*F)^5 ≤ (B*F)^5
  refine Nat.le_of_mul_le_mul_right (c := W^5) ?_ (pow_pos hW _)
  calc
    _ = B * F^5 * (2^t * (H*W)^5) := by ring
    _ ≤ B * F^5 * (2^t * R^5) := by gcongr
    _ ≤ B * F^5 * (W^5 * B^4) := Nat.mul_le_mul_left _ hblock
    _ = _ := by ring

private lemma pow_two_strict (t : ℕ) (ht : 2 ≤ t) : t+1 < 2^t := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases hs : 2 ≤ t
    · have h := ih hs
      rw [pow_succ]
      omega
    · have : t = 1 := by omega
      subst t; decide

private lemma hitting (t : ℕ) (ht : 2 ≤ t) :
    ∃ p : Fin 5 → Equiv.Perm (Vertices t), ∀ h ≤ t, ∀ f : Vertices t → Fin 3,
      count f = profile t h → ∃ i v, ¬ compatible (f v) (f (p i v)) := by
  classical
  let C (h : ℕ) := words (V := Vertices t) (profile t h)
  let U (h : ℕ) := (C h).biUnion avoidTuples
  let T := (Fintype.card (Equiv.Perm (Vertices t)))^5
  have hT : 0 < T := pow_pos Fintype.card_pos _
  have bound (h : ℕ) (hh : h ≤ t) : 2^t * (U h).card ≤ T := by
    by_cases hB : (C h).card = 0
    · have hz : C h = ∅ := card_eq_zero.mp hB
      simp [U,hz]
    have hp : 0 < (C h).card := Nat.pos_of_ne_zero hB
    have s := Finset.card_biUnion_le (s := C h) (t := avoidTuples)
    refine Nat.le_of_mul_le_mul_right (c := (C h).card) ?_ hp
    calc
      _ = (2^t * (C h).card) * (U h).card := by ring
      _ ≤ (2^t * (C h).card) * ∑ f ∈ C h, (avoidTuples f).card := Nat.mul_le_mul_left _ s
      _ = ∑ f ∈ C h, 2^t * (C h).card * (avoidTuples f).card := Finset.mul_sum ..
      _ ≤ ∑ _f ∈ C h, T := sum_le_sum fun f hf => profile_budget hh f (mem_filter.mp hf).2
      _ = _ := by simp [Nat.mul_comm]
  have scale := pow_two_strict t ht
  let bad := (range (t+1)).biUnion U
  have total : (univ : Finset (Fin 5 → Equiv.Perm (Vertices t))).card = T := by simp [T]
  have gap : bad.card < (univ : Finset (Fin 5 → Equiv.Perm (Vertices t))).card := by
    rw [total]
    have hscaled : 2^t * bad.card ≤ (t+1)*T := calc
      _ ≤ 2^t * ∑ h ∈ range (t+1), (U h).card := Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ = ∑ h ∈ range (t+1), 2^t * (U h).card := Finset.mul_sum ..
      _ ≤ ∑ _h ∈ range (t+1), T := sum_le_sum fun h hh => bound h (by simpa using hh)
      _ = _ := by simp
    exact Nat.lt_of_mul_lt_mul_left (hscaled.trans_lt (Nat.mul_lt_mul_of_pos_right scale hT))
  obtain ⟨p,_,hp⟩ := exists_mem_notMem_of_card_lt_card gap
  refine ⟨p,?_⟩
  intro h hh f hf
  by_contra! hn
  apply hp
  exact mem_biUnion.mpr ⟨h,mem_range.mpr (by omega),mem_biUnion.mpr
    ⟨f,mem_filter.mpr ⟨mem_univ _,hf⟩,Fintype.mem_piFinset.mpr fun i =>
      mem_filter.mpr ⟨mem_univ _,hn i⟩⟩⟩

private lemma sum_count {V : Type*} [Fintype V] [DecidableEq V] (f : V → Fin 3) :
    count f 0 + count f 1 + count f 2 = Fintype.card V := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset V))
    (t := (univ : Finset (Fin 3))) (f := f) (fun _ _ => mem_univ _)
  simpa [Fin.sum_univ_three,count,add_assoc] using h.symm

private lemma make_labels {V : Type*} [Fintype V] [DecidableEq V] (A B : Finset V) (hd : Disjoint A B) :
    ∃ f : V → Fin 3, count f 0 = A.card ∧ count f 1 = B.card ∧
      (∀ v, f v = 0 ↔ v ∈ A) ∧ (∀ v, f v = 1 ↔ v ∈ B) := by
  classical
  let f (v : V) : Fin 3 := if v ∈ A then 0 else if v ∈ B then 1 else 2
  have hz (v : V) : f v = 0 ↔ v ∈ A := by
    by_cases ha : v ∈ A <;> by_cases hb : v ∈ B <;> simp [f,ha,hb]
  have ho (v : V) : f v = 1 ↔ v ∈ B := by
    by_cases ha : v ∈ A
    · simp [f,ha,Finset.disjoint_left.mp hd ha]
    · by_cases hb : v ∈ B <;> simp [f,ha,hb]
  refine ⟨f,?_,?_,hz,ho⟩
  · simp [count,hz]
  · simp [count,ho]

private lemma crossing {t : ℕ} (ht : 2006 ≤ t) (p : Fin 5 → Equiv.Perm (Vertices t))
    (hit : ∀ h ≤ t, ∀ f : Vertices t → Fin 3,
      count f = profile t h → ∃ i v, ¬ compatible (f v) (f (p i v)))
    (A B : Finset (Vertices t)) (hd : Disjoint A B)
    (ha : A.card ≤ B.card) (hb : B.card ≤ 8002*t)
    (hab : 20000*t ≤ A.card+B.card+8002*t) :
    ∃ i v, (v ∈ A ∧ p i v ∈ B) ∨ (v ∈ B ∧ p i v ∈ A) := by
  classical
  let h := min t ((A.card-3992*t)/2006)
  have hh : h ≤ t := min_le_left _ _
  have h0 : profile t h 0 ≤ A.card := by
    change 5998*h + 3992*(t-h) ≤ _
    dsimp [h]
    omega
  have h1 : profile t h 1 ≤ B.card := by
    change 5998*h + 8004*(t-h) ≤ _
    dsimp [h]
    omega
  obtain ⟨A',hA',hca⟩ := Finset.exists_subset_card_eq h0
  obtain ⟨B',hB',hcb⟩ := Finset.exists_subset_card_eq h1
  obtain ⟨f,fa,fb,memA,memB⟩ := make_labels A' B' (hd.mono hA' hB')
  obtain ⟨i,v,bad⟩ := hit h hh f (by
    funext j
    fin_cases j
    · exact fa.trans hca
    · exact fb.trans hcb
    · have H := sum_count f
      rw [fa,fb,hca,hcb] at H
      change (5998*h + 3992*(t-h)) + (5998*h + 8004*(t-h)) + count f 2 =
        Fintype.card (Fin t × Fin 20000) at H
      simp only [Fintype.card_prod,Fintype.card_fin] at H
      change count f 2 = 8004*h + 8004*(t-h)
      omega)
  refine ⟨i,v,?_⟩
  unfold compatible at bad
  rcases not_not.mp bad with h | h
  · exact Or.inl ⟨hA' ((memA _).mp h.1), hB' ((memB _).mp h.2)⟩
  · exact Or.inr ⟨hB' ((memB _).mp h.1), hA' ((memA _).mp h.2)⟩

private def near (i j : Fin 5) : Prop := i+1=j ∨ j+1=i
private lemma near_irrefl : ∀ i : Fin 5, ¬ near i i := by unfold near; decide
private lemma no_triangle : ∀ i j k : Fin 5, near i j → near j k → ¬ near i k := by
  unfold near; decide
private def shade (r z : Fin 5) : Fin 3 :=
  if z = r+2 then 0 else if z = r+3 then 1 else 2
private def unshade (r : Fin 5) (i : Fin 3) : Fin 5 :=
  if i = 0 then r+2 else if i = 1 then r+3 else r
private lemma unshade_shade : ∀ r z, ¬near r z → unshade r (shade r z) = z := by
  unfold near unshade shade; decide
private lemma adjacent_shades : ∀ r x y : Fin 5,
    (shade r x = 0 ∧ shade r y = 1 ∨ shade r x = 1 ∧ shade r y = 0) → near x y := by
  unfold shade near; decide

-- The blow-up of the five-cycle and the Ramsey-number transfer follow the construction
-- of @steveDOTdigital in the merged proof of Erdős 1182, variant brandt.
private lemma graph_exists {n : ℕ} (hn : 200000000 ≤ n) :
    ∃ G : SimpleGraph (Fin n), G.Connected ∧ G.edgeSet.ncard ≤ 6*n ∧ ¬ Erdos1182.IsTriangleGood G := by
  classical
  let t := n/20000
  have ht : 2006 ≤ t := by dsimp [t]; omega
  obtain ⟨p,hit⟩ := hitting t (by omega)
  obtain ⟨emb⟩ : Nonempty (Vertices t ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simp [Vertices,t]; omega)
  let L (z : Fin 5 × Vertices t) := s(emb z.2,emb (p z.1 z.2))
  let root : Fin n := ⟨0,by omega⟩
  let listed := Finset.univ.image L
  let spokes := Finset.univ.image fun v => s(root,v)
  let E := listed ∪ spokes
  let G := SimpleGraph.fromEdgeSet (E : Set (Sym2 (Fin n)))
  have spoke (v : Fin n) (hv : root ≠ v) : G.Adj root v :=
    (SimpleGraph.fromEdgeSet_adj _).mpr ⟨mem_union_right _ (mem_image_of_mem _ (mem_univ v)),hv⟩
  refine ⟨G,SimpleGraph.Connected.of_isUniversal (v := root) spoke,?_,?_⟩
  · have bound : G.edgeSet.ncard ≤ E.card := by
      change (SimpleGraph.fromEdgeSet _).edgeSet.ncard ≤ _
      rw [SimpleGraph.edgeSet_fromEdgeSet, ← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard Set.sdiff_subset
    have a : listed.card ≤ 5*(t*20000) := Finset.card_image_le.trans_eq (by simp [Vertices])
    have b : spokes.card ≤ n := Finset.card_image_le.trans_eq (by simp)
    have h := Finset.card_union_le listed spokes
    dsimp only [E] at bound
    dsimp only [t] at a
    omega
  · intro good
    let N := 2*n-1
    let sizes : Set ℕ := {m | ∀ D : SimpleGraph (Fin m),
      (⊤ : SimpleGraph (Fin 3)).IsContained D ∨ G.IsContained Dᶜ}
    change sInf sizes = N at good
    have ne : sizes.Nonempty := by
      by_contra! hempty
      rw [hempty] at good
      simp [N] at good
      omega
    have minimal := csInf_mem ne
    rw [good] at minimal
    let M := (2*n+4)/5
    obtain ⟨e⟩ : Nonempty (Fin N ↪ Fin 5 × Fin M) :=
      Function.Embedding.nonempty_of_card_le (by simp [M,N]; omega)
    let D : SimpleGraph (Fin N) := {
      Adj := fun a b => near (e a).1 (e b).1
      symm := ⟨fun _ _ h => Or.symm h⟩
      loopless := ⟨fun _ => near_irrefl _⟩ }
    rcases minimal D with red | blue
    · let u := red.some
      exact no_triangle _ _ _
        (u.toHom.map_rel' (show (⊤ : SimpleGraph (Fin 3)).Adj 0 1 by decide))
        (u.toHom.map_rel' (show (⊤ : SimpleGraph (Fin 3)).Adj 1 2 by decide))
        (u.toHom.map_rel' (show (⊤ : SimpleGraph (Fin 3)).Adj 0 2 by decide))
    · let u := blue.some
      let color (v : Fin n) : Fin 5 := (e (u v)).1
      let r := color root
      let d (v : Vertices t) := shade r (color (emb v))
      have ok (v : Vertices t) : ¬ near r (color (emb v)) := by
        by_cases hv : root = emb v
        · rw [← hv]; exact near_irrefl _
        · exact (u.toHom.map_rel' (spoke _ hv)).2
      have cap (i : Fin 3) : count d i ≤ 8002*t := by
        have bound := Finset.card_le_card_of_injOn
          (s := (univ.filter fun v => d v = i))
          (t := (univ : Finset (Fin M))) (fun v => (e (u (emb v))).2)
          (fun _ _ => mem_univ _) (by
            intro x hx y hy heq
            apply emb.injective
            apply u.injective
            apply e.injective
            apply Prod.ext _ heq
            change color (emb x) = color (emb y)
            have hs : d x = d y := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
            exact (unshade_shade r _ (ok x)).symm.trans
              ((congrArg (unshade r) hs).trans (unshade_shade r _ (ok y))))
        have hM : M ≤ 8002*t := by dsimp [t,M]; omega
        exact (show count d i ≤ M by simpa [count] using bound).trans hM
      let A := univ.filter fun v => d v = 0
      let B := univ.filter fun v => d v = 1
      have hd : Disjoint A B := disjoint_left.mpr fun v ha hb => by
        have x := (mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2
        exact (by decide : (0 : Fin 3) ≠ 1) x
      have total := sum_count d
      simp only [Vertices,Fintype.card_prod,Fintype.card_fin] at total
      have sum : 20000*t ≤ A.card+B.card+8002*t := by
        change 20000*t ≤ count d 0 + count d 1 + 8002*t
        have := cap 2
        omega
      have bad : ∃ i v, (v ∈ A ∧ p i v ∈ B) ∨ (v ∈ B ∧ p i v ∈ A) := by
        by_cases h : A.card ≤ B.card
        · exact crossing ht p hit A B hd h (cap 1) sum
        · obtain ⟨i,v,h'⟩ := crossing ht p hit B A hd.symm (by omega) (cap 0) (by omega)
          exact ⟨i,v,h'.symm⟩
      obtain ⟨i,v,h⟩ := bad
      have badEdge : near (color (emb v)) (color (emb (p i v))) := by
        apply adjacent_shades r
        simpa only [A,B,mem_filter,mem_univ,true_and,d] using h
      have hv : emb v ≠ emb (p i v) := by
        intro h; rw [h] at badEdge; exact near_irrefl _ badEdge
      have edge : G.Adj (emb v) (emb (p i v)) :=
        (SimpleGraph.fromEdgeSet_adj _).mpr
          ⟨mem_union_left _ (mem_image_of_mem L (mem_univ (i,v))),hv⟩
      exact (u.toHom.map_rel' edge).2 badEdge

end BrandtUpper

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_brandt_expects_R1.H2 := by
  filter_upwards [Filter.eventually_ge_atTop 200000000] with n hn
  obtain ⟨G,hconn,hsmall,hbad⟩ := BrandtUpper.graph_exists hn
  have hn0 : 0 < 6*n := by omega
  suffices Erdos1182.F n ≤ 6*n-1 by omega
  unfold Erdos1182.F
  apply csSup_le'
  rintro q ⟨_,hq⟩
  by_contra! h
  exact hbad (hq G hconn (hsmall.trans (by omega)))
