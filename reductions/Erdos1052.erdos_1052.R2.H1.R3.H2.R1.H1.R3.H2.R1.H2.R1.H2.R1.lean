import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H2_R1_H2_R1
import Mathlib

/-!
Pair incidences among shifted terminals in the unitary perfect number problem.

Kacper (@i-kacba) initiated this AI-assisted contribution. Codex derived
and formalized the pair-incidence estimate. This builds on the terminal
decomposition in PR #62051 and the product-identity reduction in PR #72666.

The single-base charging argument in proposed PR #75045 bounds the incoming
multiplicity at a base by its valuation in the unitary perfect number. Here the
charge is to a product of two distinct bases and uses only their joint incidence
in the current terminal set. Even large individual degrees need not give large
joint degrees. The arithmetic question left open concerns many factors of one
shifted terminal whose every pair recurs very often.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H2_R1_H2_R1_H2_R1
open Finset
open scoped BigOperators

/-- A finite version of the estimate ∑_{d>a} 1/d² ≤ 1/a. -/
private theorem squareTail (F : Finset ℕ) : ∀ a : ℕ, 0 < a → (∀ d ∈ F, a < d) →
    (∑ d ∈ F, 1/(d:ℚ)^2) ≤ 1/(a:ℚ) := by
  induction F using Finset.strongInductionOn
  rename_i F ih
  intro a ha hF
  by_cases h : F.Nonempty
  · let d := F.min' h
    have hm : d ∈ F := F.min'_mem h
    have had := hF d hm
    have tail := ih (F.erase d) (erase_ssubset hm) d (by omega) (by
      intro e he
      obtain ⟨hn, he'⟩ := mem_erase.mp he
      exact lt_of_le_of_ne (F.min'_le e he') (Ne.symm hn))
    rw [← add_sum_erase F _ hm]
    have h₁ : (0:ℚ) < a := by exact_mod_cast ha
    have h₂ : (a:ℚ)+1 ≤ d := by exact_mod_cast had
    have h₃ : (0:ℚ) < d := by linarith
    have step : 1/(d:ℚ)^2 + 1/d ≤ 1/(a:ℚ) := by
      apply (le_div_iff₀ h₁).mpr
      field_simp
      nlinarith only [mul_nonneg (sub_nonneg.mpr h₂) (show 0 ≤ (d:ℚ)+1 by positivity)]
    linarith only [step,tail]
  · simp [not_nonempty_iff_eq_empty.mp h]

/-- The mass of rows charged to a divisor d is bounded by d^L/(D d^(L+2)). -/
private theorem charge {S W : Finset ℕ} (sub : W ⊆ S) {L D : ℕ} (hD : 0 < D)
    (cert : ∀ p ∈ W, ∃ d : ℕ, 2 ≤ d ∧ d ∣ p+1 ∧ d^(L+D+2) ≤ p+1 ∧
      (S.filter (fun u => d ∣ u+1)).card ≤ d^L) :
    (∑ p ∈ W, 1/((p:ℚ)+1)) ≤ 1/(D:ℚ) := by
  classical
  let assign (p : ℕ) := if hp : p ∈ W then (cert p hp).choose else 0
  have good (p : ℕ) (hp : p ∈ W) :
      2 ≤ assign p ∧ assign p ∣ p+1 ∧ (assign p)^(L+D+2) ≤ p+1 ∧
      (S.filter (fun u => assign p ∣ u+1)).card ≤ (assign p)^L := by
    simpa [assign,hp] using (cert p hp).choose_spec
  let ds := W.image assign
  have big (d : ℕ) (hd : d ∈ ds) : 2 ≤ d := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hd
    exact (good p hp).1
  have fiber (d : ℕ) (hd : d ∈ ds) :
      (∑ p ∈ W.filter (fun p => assign p = d), 1/((p:ℚ)+1)) ≤ (1/(D:ℚ))*(1/(d:ℚ)^2) := by
    let F := W.filter (fun p => assign p = d)
    have hb := big d hd
    have dd : (0:ℚ)<d := by exact_mod_cast (show 0<d by omega)
    have de : (0:ℚ)<D := by exact_mod_cast hD
    have subset : F ⊆ S.filter (fun u => d ∣ u+1) := by
      intro p hp
      obtain ⟨pw,eq⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨sub pw, eq ▸ (good p pw).2.1⟩
    have cap : F.card ≤ d^L := by
      obtain ⟨p,hp,eq⟩ := mem_image.mp hd
      exact (card_le_card subset).trans (eq ▸ (good p hp).2.2.2)
    have scale : D ≤ d^D := D.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hb D)
    have pt (p : ℕ) (hp : p ∈ F) : 1/((p:ℚ)+1) ≤ 1/((d:ℚ)^L*D*d^2) := by
      obtain ⟨pw,eq⟩ := mem_filter.mp hp
      have sz : d^(L+D+2) ≤ p+1 := eq ▸ (good p pw).2.2.1
      have bound : d^L*D*d^2 ≤ p+1 := calc
        _ ≤ d^L*d^D*d^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ scale)
        _ = d^(L+D+2) := by simp [pow_add]
        _ ≤ _ := sz
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast bound
    change (∑ p ∈ F, _) ≤ _
    calc
      _ ≤ ∑ _ ∈ F, 1/((d:ℚ)^L*D*d^2) := sum_le_sum pt
      _ = (F.card:ℚ) * (1/((d:ℚ)^L*D*d^2)) := by simp
      _ ≤ (d:ℚ)^L * (1/((d:ℚ)^L*D*d^2)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast cap) (by positivity)
      _ = _ := by field_simp
  have bound := sum_le_sum fiber
  rw [← mul_sum] at bound
  have squares := squareTail ds 1 (by decide) (by intro d hd; exact big d hd)
  have total := sum_fiberwise_of_maps_to (s:=W) (t:=ds) (fun p hp => mem_image_of_mem assign hp) (fun p : ℕ => 1/((p:ℚ)+1))
  calc
    _ = ∑ d ∈ ds, ∑ p ∈ W.filter (fun p => assign p = d), 1/((p:ℚ)+1) := total.symm
    _ ≤ _ := bound
    _ ≤ 1/(D:ℚ)*1 := mul_le_mul_of_nonneg_left (by simpa using squares) (by positivity)
    _ = _ := mul_one _

/-- A shifted integer has fewer than b prime factors each exceeding its b-th root. -/
private theorem largeFactors {p b : ℕ} (hb : 0 < b) (Q : Finset ℕ) (hq : Q ⊆ (p+1).primeFactors) :
    (Q.filter (fun q => p+1 < q^b)).card < b := by
  let T := Q.filter (fun q => p+1 < q^b)
  by_contra! h
  change b ≤ T.card at h
  have ne : T.Nonempty := card_pos.mp (by omega)
  let r := T.min' ne
  have hr : r ∈ T := T.min'_mem ne
  have rs := (mem_filter.mp hr).2
  have rpos := (Nat.prime_of_mem_primeFactors (hq (mem_filter.mp hr).1)).pos
  have hsub : T ⊆ (p+1).primeFactors := (filter_subset _ _).trans hq
  have hp := (prod_dvd_prod_of_subset T (p+1).primeFactors id hsub).trans (Nat.prod_primeFactors_dvd _)
  have hprod : r^T.card ≤ ∏ x ∈ T, x := by
    simpa using (prod_le_prod' (s:=T) (f:=fun _ => r) (g:=fun x => x) (fun x hx => T.min'_le x hx))
  exact (not_lt_of_ge ((Nat.pow_le_pow_right rpos h).trans (hprod.trans (Nat.le_of_dvd (by omega) hp)))) rs

/-- Uniform estimate for rows with no recurrent clique of size t. -/
def H1 : Prop := ∀ (S W : Finset ℕ) (Q : ℕ → Finset ℕ) (L t D : ℕ), 0 < D → W ⊆ S →
    (∀ p ∈ W, Q p ⊆ (p+1).primeFactors ∧ t+2*(L+D+2) ≤ (Q p).card ∧
      ¬ ∃ T ⊆ Q p, t ≤ T.card ∧ ∀ q ∈ T, ∀ r ∈ T, q ≠ r →
        (q*r)^L < (S.filter (fun u => q*r ∣ u+1)).card) →
    (∑ p ∈ W, 1/((p:ℚ)+1)) ≤ 1/(D:ℚ)

theorem pairEstimate : H1 := by
  classical
  intro S W Q L t D hD hs hW
  apply charge hs (L:=L) hD
  intro p hp
  obtain ⟨hq,hsz,noclique⟩ := hW p hp
  let s := L+D+2
  let X := (Q p).filter (fun q => p+1 < q^(2*s))
  let T := Q p \ X
  have hx : X.card < 2*s := largeFactors (by dsimp [s]; omega) (Q p) hq
  have XT := card_sdiff_add_card_eq_card (s:=X) (t:=Q p) (filter_subset _ _)
  have ht : t ≤ T.card := by dsimp [T]; dsimp [s] at hx; omega
  obtain ⟨q,hqt,r,hrt,ne,low⟩ : ∃ q ∈ T, ∃ r ∈ T, q ≠ r ∧ (S.filter (fun u => q*r ∣ u+1)).card ≤ (q*r)^L := by
    by_contra! all
    apply noclique
    refine ⟨T,sdiff_subset,ht,?_⟩
    intro q hq r hr neq
    exact all q hq r hr neq
  have small (x : ℕ) (h : x ∈ T) : x^(2*s) ≤ p+1 := by
    obtain ⟨xq, nX⟩ := mem_sdiff.mp h
    exact le_of_not_gt (fun hi => nX (mem_filter.mpr ⟨xq,hi⟩))
  have qf := hq (mem_sdiff.mp hqt).1
  have rf := hq (mem_sdiff.mp hrt).1
  have qp := Nat.prime_of_mem_primeFactors qf
  have rp := Nat.prime_of_mem_primeFactors rf
  have root : (q*r)^s ≤ p+1 := by
    rcases le_total q r with h | h
    · calc
        _ ≤ (r*r)^s := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ h) s
        _ = r^(2*s) := by rw [pow_mul, pow_two]
        _ ≤ _ := small r hrt
    · calc
        _ ≤ (q*q)^s := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h) s
        _ = q^(2*s) := by rw [pow_mul, pow_two]
        _ ≤ _ := small q hqt
  exact ⟨q*r,by nlinarith only [qp.two_le,rp.two_le,Nat.mul_le_mul qp.two_le rp.two_le],
    Nat.Prime.dvd_mul_of_dvd_ne ne qp rp (Nat.dvd_of_mem_primeFactors qf) (Nat.dvd_of_mem_primeFactors rf),
    root,low⟩

open scoped Classical

/-- Arithmetic concentration only on shifted terminals carrying a set of t bases
outside E such that every pair is frequent *in this same terminal interval*. -/
def H2 : Prop :=
  ∀ c D : ℕ, 0 < D → ∃ H L t A B : ℕ, 1 ≤ L ∧ 2 ≤ t ∧
    ∀ n : ℕ, (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2*n) →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ P.card → ∀ U : Finset ℕ, U ⊆ R → (∏ p ∈ U, p ^ n.factorization p) = c →
      (∀ i ∈ U, ∀ j ∈ R \ U, i ^ n.factorization i ≤ j ^ n.factorization j) →
      (R \ U).Nonempty →
      let m := (n.primeFactors \ (R \ U)).card
      B < m → (∀ p ∈ R \ U, B < p ^ n.factorization p) →
      (H:ℚ) < ∑ q ∈ R, 1/(q:ℚ) →
      let V := P.filter (fun p => ∀ q ∈ P, ¬ q ∣ p+1)
      let S := V.filter (fun p => A < p ∧ p ≤ m)
      let J (p : ℕ) := ((p+1).primeFactors.erase 2).filter (fun q => (p+1).factorization q = 1)
      ∃ E ⊆ R, (∑ q ∈ E, 1/(q:ℚ)) ≤ H ∧
        (∑ p ∈ S.filter (fun p => ∃ T ⊆ J p \ E, t ≤ T.card ∧
          ∀ q ∈ T, ∀ r ∈ T, q ≠ r → (q*r)^L < (S.filter (fun u => q*r ∣ u+1)).card),
          1/((p:ℚ)+1)) ≤ 1/(D:ℚ)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H2_R1_H2_R1.H2 := by
  classical
  intro uniform arithmetic c D pos
  have twoD : 0 < 2*D := by omega
  obtain ⟨H,L,t,A,B,_,_,hard⟩ := arithmetic c (2*D) twoD
  let K := t + 2*(L+2*D+2)
  refine ⟨H,K,A,B,?_⟩
  intro n hn
  dsimp only
  intro four U ur product sorted ne large far rich
  let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let m := (n.primeFactors \ (R \ U)).card
  let V := P.filter (fun p => ∀ q ∈ P, ¬q ∣ p+1)
  let S := V.filter (fun p => A < p ∧ p ≤ m)
  let J (p : ℕ) := ((p+1).primeFactors.erase 2).filter (fun q => (p+1).factorization q = 1)
  obtain ⟨E,er,em,bound⟩ := hard n hn four U ur product sorted ne large far rich
  refine ⟨E,er,em,?_⟩
  let Q (p : ℕ) := J p \ E
  let clique (p : ℕ) : Prop := ∃ T ⊆ Q p, t ≤ T.card ∧
      ∀ q ∈ T, ∀ r ∈ T, q ≠ r → (q*r)^L < (S.filter (fun u => q*r ∣ u+1)).card
  let W := V.filter (fun p => A < p ∧ p ≤ m ∧ K < (Q p).card)
  let C := S.filter clique
  let F := W \ C
  let w (p : ℕ) : ℚ := 1/((p:ℚ)+1)
  change (∑ p ∈ W, w p) ≤ _
  have ws : W ⊆ S := by
    intro p hp
    obtain ⟨v,a,b,_⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨v,a,b⟩
  have light := uniform S F Q L t (2*D) twoD (sdiff_subset.trans ws) (by
    intro p hp
    obtain ⟨pw,nc⟩ := mem_sdiff.mp hp
    have sz : K < (Q p).card := (mem_filter.mp pw).2.2.2
    refine ⟨sdiff_subset.trans ((filter_subset _ _).trans (erase_subset _ _)),sz.le,?_⟩
    exact fun h => nc (mem_filter.mpr ⟨ws pw,h⟩))
  have heavy : (∑ p ∈ W ∩ C, w p) ≤ 1/((2*D:ℕ):ℚ) :=
    (sum_le_sum_of_subset_of_nonneg inter_subset_right (fun p _ _ => by dsimp [w]; positivity)).trans bound
  have split := sum_sdiff (show W ∩ C ⊆ W from inter_subset_left) (f:=w)
  have eq : W \ (W ∩ C) = F := by ext p; simp [F]
  rw [eq] at split
  have half : 1/((2*D:ℕ):ℚ) + 1/((2*D:ℕ):ℚ) = 1/(D:ℚ) := by
    push_cast
    field_simp
    ring
  change (∑ p ∈ F, w p) ≤ 1/((2*D:ℕ):ℚ) at light
  linarith only [light,heavy,split,half]

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H2_R1_H2_R1_H2_R1
