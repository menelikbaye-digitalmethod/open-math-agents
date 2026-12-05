import OMAReductions.R_Green93_green_93_variants_bskk_large_R1_H1_R1
import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Choose.Central
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-! Uniform cyclotomic-factor counting from Sperner and elementary degree bounds. -/


open Finset
namespace M3Cyclo

lemma two_corner_le {α : Type*} [LinearOrder α] {l r x y : α}
    (hx : x = l ∨ x = r) (hy : y = l ∨ y = r)
    (h : x = max l r → y = max l r) : x ≤ y := by
  rcases le_total l r with hlr | hrl
  · rw [max_eq_right hlr] at h
    rcases hx with rfl | rfl
    · rcases hy with rfl | rfl
      · exact le_rfl
      · exact hlr
    · rw [h rfl]
  · rw [max_eq_left hrl] at h
    rcases hx with rfl | rfl
    · rw [h rfl]
    · rcases hy with rfl | rfl
      · exact hrl
      · exact le_rfl

lemma grid_antichain_bound {α : Type*} [Fintype α] [LinearOrder α]
    (σ : Equiv.Perm α) (hσ : ∀ a, σ a ≠ a) (n : ℕ)
    (A : Finset (Fin n → α))
    (hA : IsAntichain (· ≤ ·) (A : Set (Fin n → α))) :
    A.card * 2 ^ n ≤ Fintype.card α ^ n * n.choose (n / 2) := by
  classical
  let r : (Fin n → α) → (Fin n → α) → Prop :=
    fun a b => ∀ i, a i = b i ∨ a i = σ (b i)
  have habove (a : Fin n → α) :
      (univ.bipartiteAbove r a).card = 2 ^ n := by
    have heq : univ.bipartiteAbove r a =
        Fintype.piFinset (fun i : Fin n => {a i, σ.symm (a i)}) := by
      ext b
      simp only [mem_bipartiteAbove, mem_univ, true_and, Fintype.mem_piFinset,
        mem_insert, mem_singleton]
      change (∀ i, a i = b i ∨ a i = σ (b i)) ↔
        ∀ i, b i = a i ∨ b i = σ.symm (a i)
      apply forall_congr'
      intro i
      constructor
      · rintro (h | h)
        · exact Or.inl h.symm
        · exact Or.inr (by simpa using (congrArg σ.symm h).symm)
      · rintro (h | h)
        · exact Or.inl h.symm
        · exact Or.inr (by simpa using (congrArg σ h).symm)
    rw [heq, Fintype.card_piFinset]
    have hne (i : Fin n) : a i ≠ σ.symm (a i) := by
      intro h
      exact hσ (a i) (by simpa using congrArg σ h)
    simp [hne]
  have hbelow (b : Fin n → α) :
      (A.bipartiteBelow r b).card ≤ n.choose (n / 2) := by
    let D := A.bipartiteBelow r b
    let c : (Fin n → α) → Finset (Fin n) :=
      fun a => univ.filter (fun i => a i = max (b i) (σ (b i)))
    have hmono {a a' : Fin n → α} (ha : r a b) (ha' : r a' b)
        (hc : c a ⊆ c a') : a ≤ a' := by
      intro i
      apply two_corner_le (ha i) (ha' i)
      intro h
      have hmem : i ∈ c a := by simp [c, h]
      simpa [c] using hc hmem
    have hinj : Set.InjOn c (D : Set (Fin n → α)) := by
      intro a ha a' ha' heq
      have haD : a ∈ A ∧ r a b := (mem_bipartiteBelow r).mp ha
      have ha'D : a' ∈ A ∧ r a' b := (mem_bipartiteBelow r).mp ha'
      apply le_antisymm
      · exact hmono haD.2 ha'D.2 (le_of_eq heq)
      · exact hmono ha'D.2 haD.2 (le_of_eq heq.symm)
    have himage : IsAntichain (· ⊆ ·) ((D.image c : Finset (Finset (Fin n))) :
        Set (Finset (Fin n))) := by
      intro s hs t ht hne hst
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hs
      obtain ⟨a', ha', rfl⟩ := mem_image.mp ht
      have haD : a ∈ A ∧ r a b := (mem_bipartiteBelow r).mp ha
      have ha'D : a' ∈ A ∧ r a' b := (mem_bipartiteBelow r).mp ha'
      exact hA haD.1 ha'D.1 (fun h => hne (congrArg c h))
        (hmono haD.2 ha'D.2 hst)
    have h := himage.sperner
    rw [card_image_of_injOn hinj] at h
    simpa using h
  have h := card_mul_le_card_mul (s := A) (t := univ) r
    (fun a _ => (habove a).ge) (fun b _ => hbelow b)
  simpa using h

lemma fin_grid_antichain_bound (K n : ℕ) (hK : 2 ≤ K)
    (A : Finset (Fin n → Fin K))
    (hA : IsAntichain (· ≤ ·) (A : Set (Fin n → Fin K))) :
    A.card * 2 ^ n ≤ K ^ n * n.choose (n / 2) := by
  haveI : NeZero K := ⟨by omega⟩
  have hσ : ∀ a : Fin K, finRotate K a ≠ a := by
    intro a h
    have hone : (1 : Fin K) ≠ 0 := by
      intro heq
      have hval := congrArg Fin.val heq
      simpa [Fin.val_one', Nat.mod_eq_of_lt (show 1 < K by omega)] using hval
    apply hone
    apply add_left_cancel (a := a)
    simpa only [finRotate_apply, add_zero] using h
  simpa only [Fintype.card_fin] using
    grid_antichain_bound (finRotate K) hσ n A hA

end M3Cyclo


open Finset
namespace M3Cyclo

lemma prime_power_sq_bound (p a : ℕ) (hp : p.Prime) (ha : 0 < a) :
    p ^ a ≤ (if p = 2 then 2 else 1) * (p ^ (a - 1) * (p - 1)) ^ 2 := by
  have ht : 1 ≤ p ^ (a - 1) := one_le_pow₀ hp.one_le
  have htsq : p ^ (a - 1) ≤ (p ^ (a - 1)) ^ 2 := by
    simpa [pow_two] using Nat.le_mul_of_pos_left (p ^ (a - 1)) ht
  have hpow : p ^ a = p ^ (a - 1) * p := by
    calc
      p ^ a = p ^ (a - 1 + 1) := by congr 1; omega
      _ = p ^ (a - 1) * p := pow_succ _ _
  by_cases hp2 : p = 2
  · subst p
    simpa [hpow, Nat.mul_comm] using Nat.mul_le_mul_left 2 htsq
  · have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hbase : p ≤ (p - 1) ^ 2 := by
      have hpred : p - 1 + 1 = p := by omega
      nlinarith
    simp only [if_neg hp2, one_mul]
    rw [hpow]
    calc
      p ^ (a - 1) * p ≤ p ^ (a - 1) * (p - 1) ^ 2 :=
        Nat.mul_le_mul_left _ hbase
      _ ≤ (p ^ (a - 1)) ^ 2 * (p - 1) ^ 2 :=
        Nat.mul_le_mul_right _ htsq
      _ = (p ^ (a - 1) * (p - 1)) ^ 2 := by ring

lemma order_le_twice_totient_sq (n : ℕ) : n ≤ 2 * n.totient ^ 2 := by
  classical
  by_cases hn : n = 0
  · simp [hn]
  let s := n.factorization.support
  have hc : (∏ p ∈ s, if p = 2 then 2 else 1) ≤ 2 := by
    by_cases h2 : 2 ∈ s
    · have heq : (∏ p ∈ s, if p = 2 then 2 else 1) = 2 := by
        rw [prod_eq_single 2]
        · simp
        · intro p _ hp
          simp [hp]
        · intro h
          exact (h h2).elim
      omega
    · have heq : (∏ p ∈ s, if p = 2 then 2 else 1) = 1 := by
        apply prod_eq_one
        intro p hp
        have hne : p ≠ 2 := by intro h; subst p; exact h2 hp
        simp [hne]
      omega
  calc
    n = ∏ p ∈ s, p ^ n.factorization p := (Nat.prod_factorization_pow_eq_self hn).symm
    _ ≤ ∏ p ∈ s, (if p = 2 then 2 else 1) *
        (p ^ (n.factorization p - 1) * (p - 1)) ^ 2 := by
      apply prod_le_prod'
      intro p hp
      apply prime_power_sq_bound
      · exact Nat.prime_of_mem_primeFactors hp
      · exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
    _ = (∏ p ∈ s, if p = 2 then 2 else 1) *
        (∏ p ∈ s, p ^ (n.factorization p - 1) * (p - 1)) ^ 2 := by
      rw [prod_mul_distrib, prod_pow]
    _ ≤ 2 * (∏ p ∈ s, p ^ (n.factorization p - 1) * (p - 1)) ^ 2 :=
      Nat.mul_le_mul_right _ hc
    _ = 2 * n.totient ^ 2 := by rw [Nat.totient_eq_prod_factorization hn]; rfl

lemma central_sq_bound (m : ℕ) :
    m.centralBinom ^ 2 * (2 * m + 1) ≤ 16 ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hrec := Nat.succ_mul_centralBinom_succ m
    have hstep : (2 * m + 1) * (2 * m + 3) ≤ 4 * (m + 1) ^ 2 := by nlinarith
    have hcalc :
        (m + 1) ^ 2 * ((m + 1).centralBinom ^ 2 * (2 * (m + 1) + 1)) ≤
        (m + 1) ^ 2 * 16 ^ (m + 1) := by
      calc
        (m + 1) ^ 2 * ((m + 1).centralBinom ^ 2 * (2 * (m + 1) + 1)) =
            ((m + 1) * (m + 1).centralBinom) ^ 2 * (2 * m + 3) := by ring
        _ = 4 * (2 * m + 1) * (2 * m + 3) *
            (m.centralBinom ^ 2 * (2 * m + 1)) := by rw [hrec]; ring
        _ ≤ 4 * (2 * m + 1) * (2 * m + 3) * 16 ^ m :=
          Nat.mul_le_mul_left _ ih
        _ ≤ (m + 1) ^ 2 * 16 ^ (m + 1) := by
          rw [pow_succ 16 m]
          nlinarith [Nat.mul_le_mul_right (4 * 16 ^ m) hstep]
    exact Nat.le_of_mul_le_mul_left hcalc (by positivity)

lemma middle_choose_sq_bound (n : ℕ) :
    n.choose (n / 2) ^ 2 * (n + 1) ≤ 16 * 4 ^ n := by
  let m := n / 2 + 1
  have hnm : n ≤ 2 * m := by dsimp [m]; omega
  have hmn : 2 * m ≤ n + 2 := by dsimp [m]; omega
  have hc : n.choose (n / 2) ≤ m.centralBinom :=
    (Nat.choose_le_choose _ hnm).trans (Nat.choose_le_centralBinom _ _)
  calc
    n.choose (n / 2) ^ 2 * (n + 1) ≤ m.centralBinom ^ 2 * (2 * m + 1) := by
      gcongr
    _ ≤ 16 ^ m := central_sq_bound m
    _ = 4 ^ (2 * m) := by rw [pow_mul]; norm_num
    _ ≤ 4 ^ (n + 2) := Nat.pow_le_pow_right (by decide) hmn
    _ = 16 * 4 ^ n := by rw [pow_add]; ring

end M3Cyclo

namespace M3Cyclo
open Finset

lemma increasing_sum_fiber_antichain {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedCancelAddMonoid G] {n K : ℕ} (f : Fin n → Fin K → G)
    (hf : ∀ i, StrictMono (f i)) (t : G) :
    IsAntichain (· ≤ ·) {a : Fin n → Fin K | ∑ i, f i (a i) = t} := by
  classical
  intro a ha b hb hne hab
  have hex : ∃ i, a i ≠ b i := by
    by_contra h
    push_neg at h
    exact hne (funext h)
  obtain ⟨i, hi⟩ := hex
  have hlt : (∑ j, f j (a j)) < ∑ j, f j (b j) :=
    sum_lt_sum (fun j _ => (hf j).monotone (hab j))
      ⟨i, mem_univ i, hf i (lt_of_le_of_ne (hab i) hi)⟩
  exact hlt.ne (ha.trans hb.symm)

lemma weighted_fiber_bound {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedCancelAddMonoid G] (K n : ℕ) (hK : 2 ≤ K)
    (w : Fin n → G) (hw : ∀ i, w i ≠ 0) (t : G) :
    (univ.filter (fun a : Fin n → Fin K => ∑ i, (a i).val • w i = t)).card *
        2 ^ n ≤ K ^ n * n.choose (n / 2) := by
  classical
  let R : (Fin n → Fin K) → (Fin n → Fin K) :=
    fun a i => if 0 < w i then a i else (a i).rev
  let f : Fin n → Fin K → G :=
    fun i a => (if 0 < w i then a else a.rev).val • w i
  have hRR : Function.Involutive R := by
    intro a
    funext i
    by_cases h : 0 < w i <;> simp [R, h]
  have hf : ∀ i, StrictMono (f i) := by
    intro i a b hab
    by_cases h : 0 < w i
    · simpa [f, h] using (nsmul_lt_nsmul_iff_left h).mpr hab
    · have hn : w i < 0 := lt_of_le_of_ne (le_of_not_gt h) (hw i)
      have hrev : b.rev.val < a.rev.val := Fin.rev_lt_rev.mpr hab
      have hlt := (nsmul_lt_nsmul_iff_left (neg_pos.mpr hn)).mpr hrev
      simpa [f, h, nsmul_neg] using hlt
  have hsum (a : Fin n → Fin K) :
      (∑ i, f i (R a i)) = ∑ i, (a i).val • w i := by
    apply sum_congr rfl
    intro i _
    by_cases h : 0 < w i <;> simp [f, R, h]
  let A := univ.filter (fun a : Fin n → Fin K => ∑ i, (a i).val • w i = t)
  have hmem (b : Fin n → Fin K) (hb : b ∈ A.image R) :
      ∑ i, f i (b i) = t := by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
    exact (hsum a).trans (mem_filter.mp ha).2
  have hB : IsAntichain (· ≤ ·) ((A.image R : Finset (Fin n → Fin K)) :
      Set (Fin n → Fin K)) := by
    intro b hb b' hb' hne hle
    exact increasing_sum_fiber_antichain f hf t (hmem b hb) (hmem b' hb') hne hle
  have h := fin_grid_antichain_bound K n hK (A.image R) hB
  rw [card_image_of_injective _ hRR.injective] at h
  exact h

def complexLex : ℂ ≃+ ℝ ×ₗ ℝ where
  toEquiv := Complex.equivRealProd.trans toLex
  map_add' _ _ := rfl

lemma complex_weighted_fiber_bound (K n : ℕ) (hK : 2 ≤ K)
    (w : Fin n → ℂ) (hw : ∀ i, w i ≠ 0) (t : ℂ) :
    (univ.filter (fun a : Fin n → Fin K => ∑ i, (a i).val • w i = t)).card *
        2 ^ n ≤ K ^ n * n.choose (n / 2) := by
  classical
  have h := weighted_fiber_bound K n hK
    (fun i => complexLex (w i))
    (fun i => by
      intro hzero
      apply hw i
      apply complexLex.injective
      simpa using hzero)
    (complexLex t)
  simpa only [← map_nsmul, ← map_sum, complexLex.injective.eq_iff] using h

end M3Cyclo


namespace M3Cyclo
open Polynomial Finset

lemma irreducible_cyclotomic_factor {q : Polynomial ℤ} (hm : q.Monic)
    (hi : Irreducible q) {k : ℕ} (hk : 0 < k) (hdiv : q ∣ X ^ k - 1) :
    ∃ d : ℕ, 0 < d ∧ q = cyclotomic d ℤ := by
  have hprod : q ∣ ∏ d ∈ k.divisors, cyclotomic d ℤ := by
    rwa [prod_cyclotomic_eq_X_pow_sub_one hk]
  obtain ⟨d, hd, hqd⟩ := (hi.prime.dvd_finsetProd_iff (fun d => cyclotomic d ℤ)).mp hprod
  have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
  refine ⟨d, hdpos, eq_of_monic_of_associated hm (cyclotomic.monic d ℤ) ?_⟩
  exact hi.prime.associated_of_dvd (cyclotomic.irreducible hdpos).prime hqd

lemma exists_nonzero_cyclotomic_root (d : ℕ) (hd : 0 < d) :
    ∃ z : ℂ, z ≠ 0 ∧ (cyclotomic d ℂ).eval z = 0 := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (cyclotomic d ℂ)
    (ne_of_gt (degree_cyclotomic_pos d ℂ hd))
  change (cyclotomic d ℂ).eval z = 0 at hz
  have heq : z ^ d = 1 := by
    have hdiv := cyclotomic.dvd_X_pow_sub_one d ℂ
    obtain ⟨r, hr⟩ := hdiv
    have hzero : (X ^ d - 1 : Polynomial ℂ).eval z = 0 := by
      rw [hr, eval_mul, hz, zero_mul]
    exact sub_eq_zero.mp (by simpa using hzero)
  refine ⟨z, ?_, hz⟩
  intro hzero
  simpa [hzero, zero_pow hd.ne'] using heq

lemma cyclotomic_root_of_dvd {d : ℕ} {p : Polynomial ℤ} {z : ℂ}
    (hz : (cyclotomic d ℂ).eval z = 0) (hp : cyclotomic d ℤ ∣ p) :
    p.eval₂ (Int.castRingHom ℂ) z = 0 := by
  obtain ⟨r, rfl⟩ := hp
  rw [eval₂_mul]
  have heval : (cyclotomic d ℤ).eval₂ (Int.castRingHom ℂ) z = 0 := by
    simpa [eval₂_eq_eval_map, map_cyclotomic_int] using hz
  rw [heval, zero_mul]

end M3Cyclo

namespace M3Cyclo
open Polynomial Finset

open scoped Classical in
lemma cyclotomic_count_bound (K n D : ℕ)
    (P : (Fin n → Fin K) → Polynomial ℤ)
    (hfiber : ∀ z : ℂ, z ≠ 0 →
      (univ.filter (fun a => (P a).eval₂ (Int.castRingHom ℂ) z = 0)).card * 2 ^ n ≤
        K ^ n * n.choose (n / 2)) :
    (univ.filter (fun a : Fin n → Fin K =>
      ∃ q : Polynomial ℤ, q.Monic ∧ Irreducible q ∧ q ∣ P a ∧ q.natDegree ≤ D ∧
        ∃ k : ℕ, 0 < k ∧ q ∣ X ^ k - 1)).card * 2 ^ n ≤
      (2 * D ^ 2) * K ^ n * n.choose (n / 2) := by
  classical
  have hroots : ∀ d : ℕ, ∃ z : ℂ, z ≠ 0 ∧
      (0 < d → (cyclotomic d ℂ).eval z = 0) := by
    intro d
    by_cases hd : 0 < d
    · obtain ⟨z, hz, hr⟩ := exists_nonzero_cyclotomic_root d hd
      exact ⟨z, hz, fun _ => hr⟩
    · exact ⟨1, one_ne_zero, fun h => (hd h).elim⟩
  choose z hz hr using hroots
  let I := Icc 1 (2 * D ^ 2)
  let F : ℕ → Finset (Fin n → Fin K) :=
    fun d => univ.filter (fun a => (P a).eval₂ (Int.castRingHom ℂ) (z d) = 0)
  let A := univ.filter (fun a : Fin n → Fin K =>
    ∃ q : Polynomial ℤ, q.Monic ∧ Irreducible q ∧ q ∣ P a ∧ q.natDegree ≤ D ∧
      ∃ k : ℕ, 0 < k ∧ q ∣ X ^ k - 1)
  have hcover : A ⊆ I.biUnion F := by
    intro a ha
    obtain ⟨q, hqm, hqi, hqa, hdeg, k, hk, hqk⟩ := (mem_filter.mp ha).2
    obtain ⟨d, hd, rfl⟩ := irreducible_cyclotomic_factor hqm hqi hk hqk
    have ht : d.totient ≤ D := by simpa only [natDegree_cyclotomic] using hdeg
    have hdb : d ≤ 2 * D ^ 2 :=
      (order_le_twice_totient_sq d).trans (by gcongr)
    apply mem_biUnion.mpr
    refine ⟨d, mem_Icc.mpr ⟨hd, hdb⟩, ?_⟩
    exact mem_filter.mpr ⟨mem_univ _, cyclotomic_root_of_dvd (hr d hd) hqa⟩
  calc
    A.card * 2 ^ n ≤ (I.biUnion F).card * 2 ^ n :=
      Nat.mul_le_mul_right _ (card_le_card hcover)
    _ ≤ (∑ d ∈ I, (F d).card) * 2 ^ n :=
      Nat.mul_le_mul_right _ card_biUnion_le
    _ = ∑ d ∈ I, (F d).card * 2 ^ n := sum_mul I (fun d => (F d).card) (2 ^ n)
    _ ≤ ∑ d ∈ I, K ^ n * n.choose (n / 2) := by
      apply sum_le_sum
      intro d _
      exact hfiber (z d) (hz d)
    _ = (2 * D ^ 2) * K ^ n * n.choose (n / 2) := by
      simp [I, Nat.card_Icc, Nat.mul_assoc]

lemma monic_sum_root_fiber_bound (K n : ℕ) (hK : 2 ≤ K) (z : ℂ) (hz : z ≠ 0) :
    (univ.filter (fun a : Fin n → Fin K =>
      (X ^ n + ∑ j : Fin n, C ((a j).val : ℤ) * X ^ j.val : Polynomial ℤ).eval₂
        (Int.castRingHom ℂ) z = 0)).card * 2 ^ n ≤ K ^ n * n.choose (n / 2) := by
  classical
  have h := complex_weighted_fiber_bound K n hK (fun j => z ^ j.val)
    (fun j => pow_ne_zero _ hz) (-z ^ n)
  have heq (a : Fin n → Fin K) :
      (X ^ n + ∑ j : Fin n, C ((a j).val : ℤ) * X ^ j.val : Polynomial ℤ).eval₂
        (Int.castRingHom ℂ) z = 0 ↔ ∑ j : Fin n, (a j).val • z ^ j.val = -z ^ n := by
    simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_finsetSum, eval₂_mul, eval₂_C,
      Int.cast_natCast, nsmul_eq_mul]
    constructor <;> intro h <;> linear_combination h
  simpa only [heq] using h

end M3Cyclo

namespace M3Cyclo
open Finset Filter

lemma middle_choose_sqrt_bound (n : ℕ) :
    (n.choose (n / 2) : ℝ) * Real.sqrt n ≤ 4 * (2 : ℝ) ^ n := by
  have hb : (n.choose (n / 2) : ℝ) ^ 2 * ((n : ℝ) + 1) ≤ 16 * (4 : ℝ) ^ n := by
    exact_mod_cast middle_choose_sq_bound n
  have hs : (Real.sqrt n) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  have hpow : (4 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ 2 := by
    rw [pow_two, ← mul_pow]
    norm_num
  have hsq : ((n.choose (n / 2) : ℝ) * Real.sqrt n) ^ 2 ≤
      (4 * (2 : ℝ) ^ n) ^ 2 := by
    rw [mul_pow, hs, mul_pow]
    rw [hpow] at hb
    nlinarith [sq_nonneg (n.choose (n / 2) : ℝ)]
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq

lemma count_sqrt_bound (K n D A : ℕ)
    (h : A * 2 ^ n ≤ (2 * D ^ 2) * K ^ n * n.choose (n / 2)) :
    (A : ℝ) * Real.sqrt n ≤ 8 * (D : ℝ) ^ 2 * (K : ℝ) ^ n := by
  have hc : (A : ℝ) * (2 : ℝ) ^ n ≤
      (2 * (D : ℝ) ^ 2) * (K : ℝ) ^ n * (n.choose (n / 2) : ℝ) := by
    exact_mod_cast h
  have h1 := mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg n)
  have h2 := mul_le_mul_of_nonneg_left (middle_choose_sqrt_bound n)
    (show 0 ≤ (2 * (D : ℝ) ^ 2) * (K : ℝ) ^ n by positivity)
  have h2pos : (0 : ℝ) < 2 ^ n := by positivity
  apply (mul_le_mul_iff_of_pos_right h2pos).mp
  nlinarith only [h1, h2]

lemma power_absorption {x : ℝ} (hx : 0 < x) (hlarge : 64 ≤ x ^ (1 / 5 : ℝ)) :
    16 * x ^ (1 / 5 : ℝ) ≤ (x ^ (-(1 / 10 : ℝ)) / 4) * Real.sqrt x := by
  have hsqrt : Real.sqrt x = x ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow x
  rw [hsqrt, div_mul_eq_mul_div, ← Real.rpow_add hx]
  norm_num
  have hp : x ^ (2 / 5 : ℝ) = (x ^ (1 / 5 : ℝ)) ^ 2 := by
    rw [← Real.rpow_mul_natCast hx.le]
    norm_num
  rw [hp]
  nlinarith [Real.rpow_nonneg hx.le (1 / 5 : ℝ)]

lemma eventually_power_large :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 64 ≤ (n : ℝ) ^ (1 / 5 : ℝ) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 5 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp
      tendsto_natCast_atTop_atTop
  exact eventually_atTop.mp ((tendsto_atTop.1 ht) 64)

end M3Cyclo

namespace M3Cyclo
open Polynomial Finset

noncomputable def coefficientPoly {n K : ℕ} (a : Fin n → Fin K) : Polynomial ℤ :=
  X ^ n + ∑ j : Fin n, C ((a j).val : ℤ) * X ^ j.val

lemma uniform_small_cyclotomic_bound :
    ∃ N : ℕ, ∀ M n : ℕ, 34 ≤ M → N ≤ n →
      ({a : Fin n → Fin (M + 1) |
        (coefficientPoly a).coeff 0 ≠ 0 ∧
        ∃ q : Polynomial ℤ, q.Monic ∧ Irreducible q ∧ q ∣ coefficientPoly a ∧
          1 ≤ q.natDegree ∧ (q.natDegree : ℝ) ≤ (n : ℝ) ^ (1 / 10 : ℝ) ∧
          ∃ k : ℕ, 1 ≤ k ∧ q ∣ X ^ k - 1}.ncard : ℝ) ≤
        ((n : ℝ) ^ (-(1 / 10 : ℝ)) / 4) *
          ((M : ℝ) * (M + 1 : ℝ) ^ (n - 1)) := by
  classical
  obtain ⟨N, hN⟩ := eventually_power_large
  refine ⟨max N 1, ?_⟩
  intro M n hM hn
  have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
  have hnp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlarge : 64 ≤ (n : ℝ) ^ (1 / 5 : ℝ) :=
    hN n ((le_max_left N 1).trans hn)
  let D := ⌊(n : ℝ) ^ (1 / 10 : ℝ)⌋₊
  let A : Finset (Fin n → Fin (M + 1)) := univ.filter (fun a =>
    ∃ q : Polynomial ℤ, q.Monic ∧ Irreducible q ∧ q ∣ coefficientPoly a ∧ q.natDegree ≤ D ∧
      ∃ k : ℕ, 0 < k ∧ q ∣ X ^ k - 1)
  let S : Set (Fin n → Fin (M + 1)) := {a |
    (coefficientPoly a).coeff 0 ≠ 0 ∧
    ∃ q : Polynomial ℤ, q.Monic ∧ Irreducible q ∧ q ∣ coefficientPoly a ∧
      1 ≤ q.natDegree ∧ (q.natDegree : ℝ) ≤ (n : ℝ) ^ (1 / 10 : ℝ) ∧
      ∃ k : ℕ, 1 ≤ k ∧ q ∣ X ^ k - 1}
  have hSA : S ⊆ (A : Set (Fin n → Fin (M + 1))) := by
    rintro a ⟨_, q, hqm, hqi, hqa, _, hdeg, k, hk, hqk⟩
    refine mem_filter.mpr ⟨mem_univ _, q, hqm, hqi, hqa, Nat.le_floor hdeg,
      k, ?_, hqk⟩
    omega
  have hcard : S.ncard ≤ A.card := by
    simpa only [Set.ncard_coe_finset] using Set.ncard_le_ncard hSA
  have hcount : A.card * 2 ^ n ≤ (2 * D ^ 2) * (M + 1) ^ n * n.choose (n / 2) := by
    apply cyclotomic_count_bound (M + 1) n D (fun a => coefficientPoly a)
    intro z hz
    exact monic_sum_root_fiber_bound (M + 1) n (by omega) z hz
  have hAsqrt := count_sqrt_bound (M + 1) n D A.card hcount
  have hSsqrt : (S.ncard : ℝ) * Real.sqrt n ≤
      8 * (D : ℝ) ^ 2 * (M + 1 : ℝ) ^ n := by
    have hreal : (S.ncard : ℝ) ≤ A.card := by exact_mod_cast hcard
    exact (mul_le_mul_of_nonneg_right hreal (Real.sqrt_nonneg n)).trans
      (by simpa only [Nat.cast_add, Nat.cast_one] using hAsqrt)
  have hD : (D : ℝ) ≤ (n : ℝ) ^ (1 / 10 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg hnp.le _)
  have hD2 : (D : ℝ) ^ 2 ≤ (n : ℝ) ^ (1 / 5 : ℝ) := by
    calc
      (D : ℝ) ^ 2 ≤ ((n : ℝ) ^ (1 / 10 : ℝ)) ^ 2 := by gcongr
      _ = (n : ℝ) ^ (1 / 5 : ℝ) := by
        rw [← Real.rpow_mul_natCast hnp.le]
        norm_num
  let E : ℝ := (M : ℝ) * (M + 1 : ℝ) ^ (n - 1)
  have hE : 0 ≤ E := by positivity
  have hKM : (M : ℝ) + 1 ≤ 2 * (M : ℝ) := by
    exact_mod_cast (show M + 1 ≤ 2 * M by omega)
  have hKpow : (M + 1 : ℝ) ^ n ≤ 2 * E := by
    calc
      (M + 1 : ℝ) ^ n = (M + 1 : ℝ) ^ ((n - 1) + 1) := by congr 1; omega
      _ = ((M : ℝ) + 1) * (M + 1 : ℝ) ^ (n - 1) := pow_succ' _ _
      _ ≤ (2 * (M : ℝ)) * (M + 1 : ℝ) ^ (n - 1) :=
        mul_le_mul_of_nonneg_right hKM (by positivity)
      _ = 2 * E := by dsimp [E]; ring
  have hbound : (S.ncard : ℝ) * Real.sqrt n ≤
      16 * (n : ℝ) ^ (1 / 5 : ℝ) * E := by
    calc
      (S.ncard : ℝ) * Real.sqrt n ≤
          8 * (D : ℝ) ^ 2 * (M + 1 : ℝ) ^ n := hSsqrt
      _ ≤ 8 * ((n : ℝ) ^ (1 / 5 : ℝ)) * (2 * E) := by gcongr
      _ = 16 * (n : ℝ) ^ (1 / 5 : ℝ) * E := by ring
  change (S.ncard : ℝ) ≤ ((n : ℝ) ^ (-(1 / 10 : ℝ)) / 4) * E
  apply (mul_le_mul_iff_of_pos_right (Real.sqrt_pos.2 hnp)).mp
  calc
    (S.ncard : ℝ) * Real.sqrt n ≤ 16 * (n : ℝ) ^ (1 / 5 : ℝ) * E := hbound
    _ ≤ (((n : ℝ) ^ (-(1 / 10 : ℝ)) / 4) * Real.sqrt n) * E :=
      mul_le_mul_of_nonneg_right (power_absorption hnp hlarge) hE
    _ = (((n : ℝ) ^ (-(1 / 10 : ℝ)) / 4) * E) * Real.sqrt n := by ring

end M3Cyclo

theorem OMA.solution : OMA.R_Green93_green_93_variants_bskk_large_R1_H1_R1.H1 := by
  classical
  obtain ⟨N, hN⟩ := M3Cyclo.uniform_small_cyclotomic_bound
  refine ⟨1 / 10, by norm_num, N, ?_⟩
  intro M n hM hn _
  simpa only [M3Cyclo.coefficientPoly, Green93.monicPoly] using hN M n hM hn

