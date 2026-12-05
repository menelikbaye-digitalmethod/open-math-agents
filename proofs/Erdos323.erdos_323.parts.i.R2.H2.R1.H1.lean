import OMAReductions.R_Erdos323_erdos_323_parts_i_R2_H2_R1

/-! # The finite two-square bound and the higher-power multiplicity criterion -/
-- Credit: @Aranduil

open Finset
open scoped Pointwise
namespace Erdos323Counts

private lemma prime_factor_bound {j p : ℕ} (hj : 0 < j) (hp : p.Prime) (e : ℕ) :
    (e+1)^j ≤ (if p < 2^j then j^j else 1) * p^e := by
  split_ifs with h
  · have hq : e / j < 2 ^ (e / j) := Nat.lt_two_pow_self
    have hm := Nat.mod_lt e hj
    have he := Nat.mod_add_div e j
    have hsplit : e + 1 ≤ j * (e / j + 1) := by nlinarith
    have h1 : e + 1 ≤ j * 2^(e / j) :=
      hsplit.trans (Nat.mul_le_mul_left j (by omega))
    calc
      _ ≤ (j * 2^(e / j))^j := Nat.pow_le_pow_left h1 j
      _ = j^j * 2^((e / j) * j) := by rw [mul_pow, pow_mul]
      _ ≤ j^j * p^e := Nat.mul_le_mul_left _ <|
        (Nat.pow_le_pow_left hp.two_le _).trans
          (Nat.pow_le_pow_right hp.pos (Nat.div_mul_le_self e j))
  · simp only [one_mul]
    calc
      _ ≤ (2^e)^j := Nat.pow_le_pow_left (show e + 1 ≤ 2 ^ e from Nat.lt_two_pow_self) j
      _ = (2^j)^e := by rw [← pow_mul, ← pow_mul, Nat.mul_comm e j]
      _ ≤ _ := Nat.pow_le_pow_left (by omega) e

theorem divisor_power_bound (j n : ℕ) (hj : 0 < j) (hn : 0 < n) :
    n.divisors.card ^ j ≤ (j^j)^(2^j) * n := by
  rw [Nat.card_divisors hn.ne', ← Finset.prod_pow]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, ((if p < 2^j then j^j else 1) * p ^ n.factorization p) :=
      Finset.prod_le_prod' fun p hp => prime_factor_bound hj (Nat.prime_of_mem_primeFactors hp) _
    _ = (j^j)^(n.primeFactors.filter (· < 2^j)).card * n := by
      rw [Finset.prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hn.ne',
        ← Finset.prod_filter]
      simp
    _ ≤ _ := by
      apply Nat.mul_le_mul_right
      apply Nat.pow_le_pow_right (by positivity)
      simpa using Finset.card_le_card (show n.primeFactors.filter (· < 2^j) ⊆ range (2^j) by
        intro a ha
        exact Finset.mem_range.mpr (Finset.mem_filter.mp ha).2)

def squares (t : ℕ) := (range t).image fun a => a ^ 2

private lemma recover_square {t u : ℕ} (h : u ∈ squares t) : u.sqrt ^ 2 = u := by
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h
  simp

private def fiber (S : Finset ℕ) (a b : ℕ) :=
  (S ×ˢ S).filter fun z => a + z.1 = b + z.2

private lemma positive_fiber {t a b : ℕ} (hab : a < b) :
    (fiber (squares t) a b).card ≤ (b-a).divisors.card := by
  let S := squares t
  have info {u v : ℕ} (h : (u,v) ∈ fiber S a b) :
      u.sqrt ^ 2 = u ∧ v.sqrt ^ 2 = v ∧ v.sqrt < u.sqrt ∧
        (u.sqrt + v.sqrt) * (u.sqrt - v.sqrt) = b - a := by
    obtain ⟨huv, heq⟩ := Finset.mem_filter.mp h
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
    change a + u = b + v at heq
    have hu' : u.sqrt ^ 2 = u := recover_square hu
    have hv' : v.sqrt ^ 2 = v := recover_square hv
    refine ⟨hu', hv', ?_, ?_⟩
    · by_contra! hle
      have := Nat.pow_le_pow_left hle 2
      omega
    · rw [← Nat.sq_sub_sq, hu', hv']
      omega
  apply Finset.card_le_card_of_injOn (fun z : ℕ × ℕ => z.1.sqrt - z.2.sqrt)
  · rintro ⟨u,v⟩ h
    have hi := info h
    exact Nat.mem_divisors.mpr ⟨⟨u.sqrt + v.sqrt, by simpa [Nat.mul_comm] using hi.2.2.2.symm⟩, by omega⟩
  · rintro ⟨u,v⟩ h₁ ⟨w,z⟩ h₂ hgap
    change u.sqrt - v.sqrt = w.sqrt - z.sqrt at hgap
    obtain ⟨hu,hv,hl,hprod⟩ := info h₁
    obtain ⟨hw,hz,hl',hprod'⟩ := info h₂
    rw [← hgap] at hprod'
    have hsum := Nat.mul_right_cancel (show 0 < u.sqrt - v.sqrt by omega) (hprod.trans hprod'.symm)
    have h1 : u.sqrt = w.sqrt := by omega
    have h2 : v.sqrt = z.sqrt := by omega
    rw [← hu, ← hv, ← hw, ← hz, h1, h2]

private lemma fiber_symm (S : Finset ℕ) (a b : ℕ) :
    (fiber S a b).card = (fiber S b a).card := by
  apply Finset.card_equiv (Equiv.prodComm _ _)
  rintro ⟨u,v⟩
  simp [fiber, and_comm, eq_comm]

private lemma energy_bound (S : Finset ℕ) (D : ℕ)
    (h : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (fiber S a b).card ≤ D) :
    S.addEnergy S ≤ (D+1)*S.card^2 := by
  have hd (a : ℕ) : (fiber S a a).card = S.card := by
    have heq : fiber S a a = S.diag := by
      ext ⟨u,v⟩
      simp [fiber, Finset.mem_diag]
      aesop
    rw [heq, Finset.diag_card]
  have hsum : S.addEnergy S = ∑ a ∈ S, ∑ b ∈ S, (fiber S a b).card := by
    simp only [Finset.addEnergy, Finset.card_filter, Finset.sum_product, fiber]
  rw [hsum]
  calc
    _ ≤ ∑ a ∈ S, ∑ b ∈ S, ((if b = a then S.card else 0) + D) := by
      apply Finset.sum_le_sum
      intro a ha
      apply Finset.sum_le_sum
      intro b hb
      by_cases he : b = a
      · subst b
        simp [hd]
      · simpa [he] using h a ha b hb (Ne.symm he)
    _ = _ := by
      simp [Finset.sum_add_distrib, Finset.sum_ite_eq']
      ring

private def divisorMax (x : ℕ) := (range (x+1)).sup fun n => n.divisors.card

private lemma max_le {x n : ℕ} (hn : n ≤ x) : n.divisors.card ≤ divisorMax x :=
  Finset.le_sup (f := fun n : ℕ => n.divisors.card) (Finset.mem_range.mpr (by omega))

private lemma max_pow (x j : ℕ) (hj : 0 < j) : (divisorMax x)^j ≤ (j^j)^(2^j) * x := by
  have hn : (range (x+1)).Nonempty := ⟨0, by simp⟩
  obtain ⟨n, hm, he⟩ := Finset.sup_mem_of_nonempty (f := fun z : ℕ => z.divisors.card) hn
  change n.divisors.card = divisorMax x at he
  rw [← he]
  have hnx : n ≤ x := by simpa using Finset.mem_range.mp hm
  rcases Nat.eq_zero_or_pos n with rfl | hp
  · simp [Nat.zero_pow hj]
  · exact (divisor_power_bound j n hj hp).trans (Nat.mul_le_mul_left _ hnx)

private theorem sum_square_count (x : ℕ) (hx : 1 ≤ x) :
    x ≤ 4 * (divisorMax x) * Erdos323.f 2 2 x := by
  let t := (x / 2).sqrt + 1
  let S := squares t
  have hroot := Nat.sqrt_le' (x/2)
  have hnext : x / 2 < t^2 := Nat.lt_succ_sqrt' (x/2)
  have hxt : x ≤ 2*t^2 := by omega
  have hS (u : ℕ) (hu : u ∈ S) : u ≤ x / 2 := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hu
    have hl := Finset.mem_range.mp ha
    exact (Nat.pow_le_pow_left (show a ≤ (x / 2).sqrt by exact Nat.le_of_lt_succ hl) 2).trans hroot
  have hc : S.card = t := by
    rw [show S = (range t).image (fun n => n^2) from rfl, Finset.card_image_of_injective]
    · simp
    · intro a b hab
      simpa using congrArg Nat.sqrt hab
  have hD : 1 ≤ divisorMax x := by simpa using max_le (n := 1) hx
  have henergy : S.addEnergy S ≤ (divisorMax x+1)*S.card^2 := by
    apply energy_bound
    intro a ha b hb hab
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact (positive_fiber hlt).trans (max_le (by have := hS b hb; omega))
    · rw [fiber_symm]
      exact (positive_fiber hgt).trans (max_le (by have := hS a ha; omega))
  have hsums : (S+S).card ≤ Erdos323.f 2 2 x := by
    rw [← Set.ncard_coe_finset]
    apply Set.ncard_le_ncard
    · intro n hn
      obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_add.mp hn
      have hub := hS u hu
      have hvb := hS v hv
      refine ⟨by omega, ![u.sqrt, v.sqrt], ?_⟩
      simp [Fin.sum_univ_two, recover_square hu, recover_square hv]
    · exact (Set.finite_le_nat x).subset (fun _ hn => hn.1)
  have hcauchy := Finset.le_card_add_mul_addEnergy S S
  have hmult := hcauchy.trans (Nat.mul_le_mul hsums henergy)
  rw [hc] at hmult
  have hcancel : t^2 ≤ Erdos323.f 2 2 x * (divisorMax x + 1) := by
    apply Nat.le_of_mul_le_mul_left (c := t^2) _ (by dsimp [t]; positivity)
    simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hmult
  calc
    x ≤ 2*t^2 := hxt
    _ ≤ 2*(Erdos323.f 2 2 x * (divisorMax x+1)) := Nat.mul_le_mul_left _ hcancel
    _ ≤ _ := by nlinarith [Nat.mul_le_mul_left (Erdos323.f 2 2 x) hD]

theorem two_square_case (j : ℕ) (hj : 0 < j) (x : ℕ) (hx : 1 ≤ x) :
    x^j ≤ (4 * j^(2^j))^j * Erdos323.f 2 2 x ^ j * x := by
  have hb := Nat.pow_le_pow_left (sum_square_count x hx) j
  calc
    _ ≤ (4^j * (divisorMax x)^j) * (Erdos323.f 2 2 x)^j := by simpa [mul_pow] using hb
    _ ≤ (4^j * ((j^j)^(2^j) * x)) * (Erdos323.f 2 2 x)^j := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (max_pow x j hj))
    _ = _ := by simp only [mul_pow, ← pow_mul]; ring

end Erdos323Counts

namespace Erdos323Multiplicity
open Finset

end Erdos323Multiplicity

theorem OMA.solution : OMA.R_Erdos323_erdos_323_parts_i_R2_H2_R1.H1 := Erdos323Counts.two_square_case
