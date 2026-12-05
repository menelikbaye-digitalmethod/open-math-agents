import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H3_R1
import Mathlib

/-! Distinct prime pairs in the odd index supply cyclotomic factors whose normalized
values are strictly between one and four thirds. Their disjoint ordinary
forests must each use a factor of the fixed core. The unitary balance and
forest path estimates are from adammcarter, and the component construction
and Mersenne tail estimates adapt VestigeClub PR 46557. The cyclotomic
product is SquarefreeBlocks.blocks_product from the parent by Acelogic. -/
namespace EvenIndexRanks
open Finset
theorem B_step {c p : ℕ} (hc : 2 ≤ c) (hp : 2 * c ≤ p + 1) :
    (1 + 1 / (c : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
  have hc' : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have hp' : 2 * (c : ℚ) ≤ p + 1 := by exact_mod_cast hp
  have h1 : (0 : ℚ) < c - 1 := by linarith
  have h2 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have h3 : (0 : ℚ) < c := by linarith
  have e : (1 + 1 / (c : ℚ)) = ((c : ℚ) + 1) / c := by field_simp
  rw [e, div_mul_div_comm, div_le_div_iff₀ (mul_pos h3 h2) h1]
  nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1) (by linarith : (0 : ℚ) ≤ (p : ℚ) + 1 - 2 * c)]

theorem B_anti {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ((b : ℚ) + 1) / ((b : ℚ) - 1) ≤ ((a : ℚ) + 1) / ((a : ℚ) - 1) := by
  have ha' : (2 : ℚ) ≤ a := by exact_mod_cast ha
  have hab' : (a : ℚ) ≤ b := by exact_mod_cast hab
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem one_add_le_B {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have e : (1 + 1 / (p : ℚ)) = ((p : ℚ) + 1) / p := by field_simp
  rw [e, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem path_bound (g : ℕ → ℕ) (β : ℕ → ℚ) : ∀ (n : ℕ) (P : Finset ℕ), P.card = n →
    (∀ p ∈ P, 0 < p) →
    (∀ p ∈ P, g p ∈ P → g p < p) →
    (∀ p ∈ P, ∀ p' ∈ P, g p ∈ P → g p = g p' → p = p') →
    (∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p) →
    (∀ p ∈ P, g p ∈ P → (1 + 1 / ((g p : ℕ) : ℚ)) * β p ≤ β (g p)) →
    ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ ∏ q ∈ P.filter (fun q => g q ∉ P), β q := by
  intro n
  induction n with
  | zero =>
    intro P hP _ _ _ _ _
    rw [Finset.card_eq_zero.mp hP]
    simp
  | succ n ih =>
    intro P hcard hpos hlt hinj hβ hstep
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqP, hqmin⟩ : ∃ q ∈ P, ∀ p ∈ P, q ≤ p :=
      ⟨P.min' hne, Finset.min'_mem P hne, fun p hp => Finset.min'_le P p hp⟩
    have hgq : g q ∉ P := fun h => absurd (hqmin _ h) (not_le.mpr (hlt q hqP h))
    have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
      have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith [hβ p hp]
    have hmem : ∀ x, x ∈ P.erase q → x ∈ P := fun x hx => Finset.mem_of_mem_erase hx
    have ih' := ih (P.erase q) (by rw [Finset.card_erase_of_mem hqP, hcard]; rfl)
      (fun p hp => hpos p (hmem p hp))
      (fun p hp hg => hlt p (hmem p hp) (hmem _ hg))
      (fun p hp p' hp' hg he => hinj p (hmem p hp) p' (hmem p' hp') (hmem _ hg) he)
      (fun p hp => hβ p (hmem p hp))
      (fun p hp hg => hstep p (hmem p hp) (hmem _ hg))
    have hqL : q ∈ P.filter (fun q => g q ∉ P) := Finset.mem_filter.mpr ⟨hqP, hgq⟩
    have hrest0 : 0 ≤ ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x :=
      Finset.prod_nonneg fun x hx =>
        (hβpos x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1).le
    have hq0 : (0 : ℚ) ≤ 1 + 1 / (q : ℚ) := by positivity
    have key : (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x ≤
        β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := by
      by_cases hpar : ∃ p ∈ P, g p = q
      · obtain ⟨p, hpP, hpq⟩ := hpar
        have hpne : p ≠ q := by
          intro h
          have := hlt p hpP (hpq ▸ hqP)
          omega
        have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            insert p ((P.filter (fun q => g q ∉ P)).erase q) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            by_cases hgx : g x = q
            · left
              exact (hinj p hpP x hxP (hpq ▸ hqP) (hpq.trans hgx.symm)).symm
            · right
              exact ⟨hxq, hxP, fun h => hx hgx h⟩
          · rintro (rfl | ⟨hxq, hxP, hx⟩)
            · exact ⟨⟨hpne, hpP⟩, fun h => absurd hpq h⟩
            · exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        have hnotin : p ∉ (P.filter (fun q => g q ∉ P)).erase q := by
          intro h
          exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2 (hpq ▸ hqP)
        rw [hset, Finset.prod_insert hnotin, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hrest0
        have := hstep p hpP (hpq ▸ hqP)
        rwa [hpq] at this
      · have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            (P.filter (fun q => g q ∉ P)).erase q := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            exact ⟨hxq, hxP, fun h => hx (fun hgx => hpar ⟨x, hxP, hgx⟩) h⟩
          · rintro ⟨hxq, hxP, hx⟩
            exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        rw [hset]
        exact mul_le_mul_of_nonneg_right (hβ q hqP) hrest0
    calc ∏ p ∈ P, (1 + 1 / (p : ℚ))
        = (1 + 1 / (q : ℚ)) * ∏ p ∈ P.erase q, (1 + 1 / (p : ℚ)) :=
          (Finset.mul_prod_erase P (fun p : ℕ => (1 + 1 / (p : ℚ))) hqP).symm
      _ ≤ (1 + 1 / (q : ℚ)) * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x :=
          mul_le_mul_of_nonneg_left ih' hq0
      _ ≤ β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := key
      _ = ∏ q ∈ P.filter (fun q => g q ∉ P), β q := Finset.mul_prod_erase _ β hqL

theorem mersenne_small {q k : ℕ} (hq : q.Prime) (hk : q + 1 = 2 ^ k) (hlt : q < 8191) :
    q = 3 ∨ q = 7 ∨ q = 31 ∨ q = 127 := by
  have hk13 : k < 13 := by
    by_contra h
    have : 2 ^ 13 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  interval_cases k <;> simp at hk <;> subst hk <;> first | omega | (norm_num at hq)

theorem two_mul_le {c p : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : c ∣ p + 1) : 2 * c ≤ p + 1 := by
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  exact Nat.le_of_dvd (by omega) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hd)

theorem exists_child (N : Finset ℕ) : ∃ g : ℕ → ℕ, ∀ p : ℕ, g p ∣ p + 1 ∧
    (g p = 1 → ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c ∈ N) ∧
    (g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ∉ N) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ p + 1 → g p ≤ c) := by
  have key : ∀ p : ℕ, ∃ x : ℕ, x ∣ p + 1 ∧
      (x = 1 → ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p + 1 → c ∈ N) ∧
      (x ≠ 1 → x.Prime ∧ x ≠ 2 ∧ x ∉ N) ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ p + 1 → x ≤ c) := by
    intro p
    by_cases h : ∃ c : ℕ, c.Prime ∧ c ≠ 2 ∧ c ∉ N ∧ c ∣ p + 1
    · classical
      refine ⟨Nat.find h, (Nat.find_spec h).2.2.2, fun h1 => ?_,
        fun _ => ⟨(Nat.find_spec h).1, (Nat.find_spec h).2.1, (Nat.find_spec h).2.2.1⟩,
        fun c hc hc2 hcN hcd => Nat.find_min' h ⟨hc, hc2, hcN, hcd⟩⟩
      exact absurd (h1 ▸ (Nat.find_spec h).1) Nat.not_prime_one
    · refine ⟨1, one_dvd _, fun _ c hc hc2 hcd => ?_, fun h1 => absurd rfl h1,
        fun c hc hc2 hcN hcd => absurd ⟨c, hc, hc2, hcN, hcd⟩ h⟩
      by_contra hcN
      exact h ⟨c, hc, hc2, hcN, hcd⟩
  exact ⟨fun p => (key p).choose, fun p => (key p).choose_spec⟩

theorem geom_bound {z c v : ℕ} (hz : c + 1 ≤ z) : ∀ (n : ℕ) (T : Finset ℕ) (i : ℕ), T.card = n →
    c + 2 ≤ v * z ^ i → (∀ j ∈ T, i ≤ j) →
    ∏ j ∈ T, (((v : ℚ) * (z : ℚ) ^ j) / ((v : ℚ) * (z : ℚ) ^ j - (c : ℚ))) ≤
      ((v : ℚ) * (z : ℚ) ^ i) / ((v : ℚ) * (z : ℚ) ^ i - ((c : ℚ) + 1)) := by
  have hc0 : (0 : ℚ) ≤ c := Nat.cast_nonneg c
  have hzq : (c : ℚ) + 1 ≤ z := by exact_mod_cast hz
  have hz1 : (1 : ℚ) ≤ z := by linarith
  have hv0 : (0 : ℚ) ≤ v := Nat.cast_nonneg v
  intro n
  induction n with
  | zero =>
    intro T i hT hi _
    have hY : (c : ℚ) + 2 ≤ (v : ℚ) * (z : ℚ) ^ i := by exact_mod_cast hi
    rw [Finset.card_eq_zero.mp hT, Finset.prod_empty, le_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    intro T i hcard hi hge
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨j0, hj0T, hj0min⟩ : ∃ q ∈ T, ∀ p ∈ T, q ≤ p :=
      ⟨T.min' hne, Finset.min'_mem T hne, fun p hp => Finset.min'_le T p hp⟩
    have hij0 : i ≤ j0 := hge j0 hj0T
    have hzpos : 0 < z := by omega
    have hi' : c + 2 ≤ v * z ^ (j0 + 1) :=
      hi.trans (Nat.mul_le_mul_left v (Nat.pow_le_pow_right hzpos (by omega)))
    have ih' := ih (T.erase j0) (j0 + 1) (by rw [Finset.card_erase_of_mem hj0T, hcard]; rfl)
      hi'
      (fun x hx => by
        have h1 := hj0min x (Finset.mem_of_mem_erase hx)
        have h2 := Finset.ne_of_mem_erase hx
        omega)
    have hY : (c : ℚ) + 2 ≤ (v : ℚ) * (z : ℚ) ^ i := by exact_mod_cast hi
    have hYX : (v : ℚ) * (z : ℚ) ^ i ≤ (v : ℚ) * (z : ℚ) ^ j0 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 hij0) hv0
    have e : (v : ℚ) * (z : ℚ) ^ (j0 + 1) = (v : ℚ) * (z : ℚ) ^ j0 * z := by ring
    rw [← Finset.mul_prod_erase T _ hj0T]
    rw [e] at ih'
    generalize (v : ℚ) * (z : ℚ) ^ j0 = X at ih' hYX ⊢
    generalize (v : ℚ) * (z : ℚ) ^ i = Y at hY hYX ⊢
    have hX0 : (0 : ℚ) ≤ X := by linarith
    have hB0 : (0 : ℚ) ≤ X / (X - c) := div_nonneg hX0 (by linarith)
    have hXz : X ≤ X * z := by nlinarith
    calc X / (X - c) * ∏ x ∈ T.erase j0, ((v : ℚ) * (z : ℚ) ^ x / ((v : ℚ) * (z : ℚ) ^ x - c))
        ≤ X / (X - c) * (X * z / (X * z - (c + 1))) := mul_le_mul_of_nonneg_left ih' hB0
      _ ≤ X / (X - (c + 1)) := by
          rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
          nlinarith [mul_nonneg (mul_nonneg hX0 hX0) (by linarith : (0 : ℚ) ≤ (z : ℚ) - c - 1),
            mul_nonneg hX0 (mul_nonneg hc0 (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1))]
      _ ≤ Y / (Y - (c + 1)) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith [mul_le_mul_of_nonneg_left hYX (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1)]

theorem two_pow_of_no_odd_prime {M : ℕ} (h : ∀ c : ℕ, c.Prime → c ≠ 2 → ¬ c ∣ M) :
    ∃ k, M = 2 ^ k := by
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd M with hk | ⟨p, hp, hpd, hodd⟩
  · exact hk
  · refine absurd hpd (h p hp ?_)
    rintro rfl
    exact absurd hodd (by decide)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- Group the simple primes descending from one divisor C of the binary source. -/
theorem component_set {P : Finset ℕ} {C S D : ℕ} (hCS : C ∣ S)
    (unique : ∀ q ∈ P, ∀ r ∈ P, ∀ s ∈ P, q ∣ r+1 → q ∣ s+1 → r=s)
    (separate : ∀ q ∈ P, q ∣ S → ∀ r ∈ P, ¬q ∣ r+1)
    (seeds : ∀ q ∈ P, q ∣ D → ¬q ∣ S)
    (reserved : ∀ q ∈ P, q ∣ D → ∀ r ∈ P, ¬q ∣ r+1) :
    ∃ T : Finset ℕ, T ⊆ P ∧
      (∀ q ∈ P, q ∣ S → (q ∈ T ↔ q ∣ C)) ∧
      (∀ q ∈ P, ∀ r ∈ P, q ∣ r+1 → (q ∈ T ↔ r ∈ T)) ∧
      (∀ q ∈ P, q ∣ D → q ∉ T) ∧
      (∀ q ∈ T, q ∣ C ∨ ∃ r ∈ T, q ∣ r+1) := by
  classical
  let edge : ℕ → ℕ → Prop := fun r q => r ∈ P ∧ q ∈ P ∧ q ∣ r+1
  let reachable : ℕ → Prop := fun q =>
    ∃ r ∈ P, r ∣ C ∧ Relation.ReflTransGen edge r q
  let T := P.filter reachable
  have hTP : T ⊆ P := Finset.filter_subset _ _
  have inc {q} (hq : q ∈ T) : q ∣ C ∨ ∃ r ∈ T, q ∣ r+1 := by
    obtain ⟨_,x,hx,hxc,path⟩ := Finset.mem_filter.mp hq
    cases path with
    | refl => exact Or.inl hxc
    | tail prev step =>
      exact Or.inr ⟨_, Finset.mem_filter.mpr ⟨step.1,x,hx,hxc,prev⟩,step.2.2⟩
  refine ⟨T,hTP,?_,?_,?_,fun _ h => inc h⟩
  · intro q hq hroot
    constructor
    · intro h
      rcases inc h with h | ⟨r,hr,hd⟩
      · exact h
      · exact False.elim (separate q hq hroot r (hTP hr) hd)
    · intro h
      exact Finset.mem_filter.mpr ⟨hq,q,hq,h,Relation.ReflTransGen.refl⟩
  · intro q hq r hr hqr
    constructor
    · intro ht
      rcases inc ht with root | ⟨s,hs,hqs⟩
      · exact False.elim (separate q hq (root.trans hCS) r hr hqr)
      · exact (unique q hq s (hTP hs) r hr hqs hqr) ▸ hs
    · intro ht
      obtain ⟨_,x,hx,hxc,path⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨hq,x,hx,hxc,path.tail ⟨hr,hq,hqr⟩⟩
  · intro q hq hD ht
    rcases inc ht with root | ⟨r,hr,hqr⟩
    · exact seeds q hq hD (root.trans hCS)
    · exact reserved q hq hD r (hTP hr) hqr

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- Factor a component product into its powers of two and three and its simple primes. -/
theorem component_factorization {X : ℕ} {T : Finset ℕ} (hX : X ≠ 0)
    (two : 2 ∣ X) (three : 3 ∣ X)
    (entries : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (support : ∀ q, q.Prime → q ≠ 2 → q ≠ 3 → (q ∣ X ↔ q ∈ T))
    (simple : ∀ p ∈ T, ¬p^2 ∣ X)
    (hprod : ∏ p ∈ X.primeFactors, p ^ X.factorization p = X) :
    X = 2^X.factorization 2 * 3^X.factorization 3 * ∏ p ∈ T, p := by
  classical
  have ht2 : 2 ∉ T := fun h => (entries 2 h).2.1 rfl
  have ht3 : 3 ∉ T := fun h => (entries 3 h).2.2 rfl
  have heq : X.primeFactors = insert 2 (insert 3 T) := by
    ext p
    by_cases h2 : p = 2
    · subst p
      simp [Nat.mem_primeFactors, Nat.prime_two, two, hX]
    by_cases h3 : p = 3
    · subst p
      simp [Nat.mem_primeFactors, Nat.prime_three, three, hX]
    simp only [Finset.mem_insert, h2, h3, false_or]
    constructor
    · intro h
      obtain ⟨hpp,hpd,_⟩ := Nat.mem_primeFactors.mp h
      exact (support p hpp h2 h3).mp hpd
    · intro h
      have hp := (entries p h).1
      exact Nat.mem_primeFactors.mpr ⟨hp,(support p hp h2 h3).mpr h,hX⟩
  have hsimple : ∀ p ∈ T, X.factorization p = 1 := by
    intro p hp
    obtain ⟨pr,h2,h3⟩ := entries p hp
    have pos := pr.factorization_pos_of_dvd hX ((support p pr h2 h3).mpr hp)
    have small : ¬ 2 ≤ X.factorization p := fun h =>
      simple p hp ((pr.pow_dvd_iff_le_factorization hX).mpr h)
    omega
  have hp : (∏ p ∈ T, p^X.factorization p) = ∏ p ∈ T, p :=
    Finset.prod_congr rfl fun p h => by rw [hsimple p h, pow_one]
  have hn : 2 ∉ insert 3 T := by simp [ht2]
  rw [heq, Finset.prod_insert hn, Finset.prod_insert ht3, hp] at hprod
  simpa only [mul_assoc] using hprod.symm

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem progression {q b : ℕ} (hq : q.Prime) (hb : Odd b) (hb3 : 3 ≤ b)
    (hsize : 2^b < q) (hm : ∃ e, q+1 = 2^e) :
    ∃ j : ℕ, q+1 = (4*2^b)*4^j := by
  obtain ⟨e,he⟩ := hm
  have h8 : 8 ≤ 2^b := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hb3
  have hbe : b < e := by
    by_contra! h
    have h' := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  have heodd : Odd e := by
    rcases Nat.even_or_odd e with ev | od
    · obtain ⟨k,hk⟩ := ev
      have hz : (2:ZMod 3)^e = 1 := by
        rw [show e=2*k by omega,pow_mul,show (2:ZMod 3)^2=1 by decide,one_pow]
      have hqz : (q:ZMod 3)+1 = (2:ZMod 3)^e := by
        simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using
          congrArg (fun n : ℕ => (n : ZMod 3)) he
      have hd : 3 ∣ q := (ZMod.natCast_eq_zero_iff _ _).mp (by linear_combination hqz + hz)
      have hq3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd
      omega
    · exact od
  have bb := Nat.odd_iff.mp hb
  have ee := Nat.odd_iff.mp heodd
  let j := (e-b-2)/2
  have hade : e=b+2+2*j := by dsimp [j]; omega
  refine ⟨j,?_⟩
  rw [he,hade,pow_add,pow_add,pow_mul]
  norm_num
  ring

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- The Graham bound on a set of Mersenne leaves strictly above a binary threshold.
The exponents are odd, so the admissible powers form a progression of ratio four. -/
theorem leaf_bound {b : ℕ} (hb : Odd b) (hb3 : 3 ≤ b) (L : Finset ℕ)
    (leaves : ∀ q ∈ L, q.Prime ∧ 2^b < q ∧ ∃ e, q+1=2^e) :
    (∏ q ∈ L, (((q:ℚ)+1)/(q-1:ℚ))) ≤
      (4*(2:ℚ)^b)/(4*(2:ℚ)^b-3) := by
  classical
  have witnesses : ∀ q ∈ L, ∃ j : ℕ, q+1=(4*2^b)*4^j := fun q hq =>
    progression (leaves q hq).1 hb hb3 (leaves q hq).2.1 (leaves q hq).2.2
  choose! J hJ using witnesses
  let f (j : ℕ) : ℚ := (4*(2:ℚ)^b*4^j)/(4*(2:ℚ)^b*4^j-2)
  have hinj : Set.InjOn J L := by
    intro q hq q' hq' he
    have h := hJ q hq
    rw [he, ←hJ q' hq'] at h
    omega
  calc
    _ = ∏ q ∈ L, f (J q) := by
      apply Finset.prod_congr rfl
      intro q hq
      have he : (q:ℚ)+1=4*2^b*4^(J q) := by exact_mod_cast hJ q hq
      have he' : (q:ℚ)-1=4*2^b*4^(J q)-2 := by linarith
      simp only [f,he,he']
    _ = ∏ j ∈ L.image J, f j := (Finset.prod_image hinj).symm
    _ ≤ _ := by
      have h := geom_bound (v := 4*2^b) (z := 4) (c := 2) (by decide)
        (L.image J).card (L.image J) 0 rfl (by
          have h := Nat.one_le_pow b 2 (by decide)
          simpa using (show 4 ≤ 4*2^b by omega)) (fun _ _ => Nat.zero_le _)
      simpa [f, show (2:ℚ)+1=3 by norm_num] using h

private theorem away_six {q : ℕ} (hq : q.Prime) (h2 : q≠2) (h3 : q≠3) : ¬q∣6 := by
  intro h
  change q ∣ 2*3 at h
  rcases hq.dvd_mul.mp h with h | h
  · exact h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
  · exact h3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem component_factor_all {X : ℕ} {T : Finset ℕ} (hX : X≠0)
    (entries : ∀ q∈T, q.Prime ∧ q≠2 ∧ q≠3)
    (support : ∀ q, q.Prime → q≠2 → q≠3 → (q∣X ↔ q∈T))
    (simple : ∀ q∈T, ¬q^2∣X) :
    X = 2^X.factorization 2 * 3^X.factorization 3 * ∏ q∈T,q := by
  have h6 : 6*X≠0 := Nat.mul_ne_zero (by decide) hX
  have s6 (q : ℕ) (hq : q.Prime) (h2 : q≠2) (h3 : q≠3) : q∣6*X ↔ q∈T := by
    rw [hq.dvd_mul, or_iff_right (away_six hq h2 h3)]
    exact support q hq h2 h3
  have sim6 (q : ℕ) (hq : q∈T) : ¬q^2∣6*X := by
    obtain ⟨hpr,h2,h3⟩ := entries q hq
    have cop := (hpr.coprime_iff_not_dvd.mpr (away_six hpr h2 h3)).pow_left 2
    exact fun hd => simple q hq (cop.dvd_of_dvd_mul_left hd)
  have h := component_factorization h6 ((by decide : 2∣6).mul_right X)
    ((by decide : 3∣6).mul_right X) entries s6 sim6 (Nat.prod_primeFactors_pow_factorization h6).symm
  have hv (p : ℕ) (hp : (6:ℕ).factorization p=1) :
      (6*X).factorization p=X.factorization p+1 := by
    rw [Nat.factorization_mul (by decide) hX, Finsupp.add_apply, hp]; omega
  rw [hv 2 (by decide +kernel), hv 3 (by decide +kernel), pow_succ, pow_succ] at h
  nlinarith only [h]


private theorem abundance {T : Finset ℕ} (hT : ∀ q∈T, q.Prime) :
    (∏ q∈T,(1+1/(q:ℚ))) =
      ((∏ q∈T,(q+1) : ℕ):ℚ)/((∏ q∈T,q : ℕ):ℚ) := by
  push_cast
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro q hq
  have h : (0:ℚ)<q := by exact_mod_cast (hT q hq).pos
  field_simp


namespace Generic
open Finset
theorem S_mem {V k K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : V * K' * ∏ p ∈ P, (p + 1) = 2 ^ k * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N)
    (hd : c ∣ V * K' * ∏ p ∈ P, (p + 1)) : c ∈ P := by
  rw [E] at hd
  rcases (Nat.Prime.dvd_mul hc).mp hd with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    rwa [(Nat.prime_dvd_prime_iff_eq hc (hP p hp).1).mp hcp]

theorem S_sq {V k K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : V * K' * ∏ p ∈ P, (p + 1) = 2 ^ k * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N) :
    ¬ c * c ∣ V * K' * ∏ p ∈ P, (p + 1) := by
  intro hd
  have hcP : c ∈ P := S_mem hP hK E hc hc2 hcz ((dvd_mul_right c c).trans hd)
  rw [E, ← Finset.mul_prod_erase P (fun p => p) hcP, mul_left_comm] at hd
  have h1 : c ∣ 2 ^ k * K * ∏ p ∈ P.erase c, p := Nat.dvd_of_mul_dvd_mul_left hc.pos hd
  rcases (Nat.Prime.dvd_mul hc).mp h1 with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    have := (Nat.prime_dvd_prime_iff_eq hc (hP p (Finset.mem_of_mem_erase hp)).1).mp hcp
    exact (Finset.ne_of_mem_erase hp) this.symm

theorem facts {V k K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : V * K' * ∏ p ∈ P, (p + 1) = 2 ^ k * K * ∏ p ∈ P, p) :
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ V → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ V → ∀ p ∈ P, ¬ c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ¬ c * c ∣ V) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → ∀ p ∈ P, ¬ c ∣ p + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc hc2 hcz p hp hd
    exact S_mem hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp p' hp' hd hd'
    by_contra hne
    apply S_sq hP hK E hc hc2 hcz
    have hsub : ({p, p'} : Finset ℕ) ⊆ P := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hp
      · rw [Finset.mem_singleton.mp hx]; exact hp'
    have h1 : (p + 1) * (p' + 1) ∣ ∏ x ∈ P, (x + 1) := by
      have := Finset.prod_dvd_prod_of_subset _ _ (fun x => x + 1) hsub
      rwa [Finset.prod_pair hne] at this
    exact ((mul_dvd_mul hd hd').trans h1).mul_left _
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left K'
    have e : K' * (V * ∏ p ∈ P, (p + 1)) = V * K' * ∏ p ∈ P, (p + 1) := by ring
    rwa [e] at h
  · intro c hc hc2 hcz hd
    exact S_sq hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp hd
    exact S_sq hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_left _).mul_right _)
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left
      V
    rwa [← mul_assoc] at h

end Generic
theorem forest_leaves (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2)
    (closed : ∀ p ∈ Q, ∀ q, q.Prime → q ≠ 2 → q ∣ p+1 → q ∈ Q)
    (unique : ∀ q ∈ Q, ∀ p ∈ Q, ∀ r ∈ Q, q ∣ p+1 → q ∣ r+1 → p=r) :
    ∃ L : Finset ℕ, L ⊆ Q ∧ (∀ q ∈ L, q.Prime ∧ ∃ e, q+1=2^e) ∧
      (∏ p∈Q,(1+1/(p:ℚ))) ≤ ∏ q∈L,(((q:ℚ)+1)/(q-1:ℚ)) := by
  classical
  obtain ⟨g,hg⟩ := exists_child (∅ : Finset ℕ)
  let β (p : ℕ) : ℚ := ((p:ℚ)+1)/(p-1:ℚ)
  let L := Q.filter (fun q => g q ∉ Q)
  have positive (p : ℕ) (hp : p ∈ Q) : 0 < p := (hQ p hp).1.pos
  have path := path_bound g β Q.card Q rfl positive
    (fun p hp hc => by
      have h := two_mul_le (hQ _ hc).1 (hQ _ hc).2 (hQ p hp).1 (hQ p hp).2 (hg p).1
      have := (hQ _ hc).1.two_le
      omega)
    (fun p hp r hr hc he => unique (g p) hc p hp r hr (hg p).1 (he ▸ (hg r).1))
    (fun p hp => one_add_le_B (hQ p hp).1.two_le)
    (fun p hp hc => B_step (hQ _ hc).1.two_le
      (two_mul_le (hQ _ hc).1 (hQ _ hc).2 (hQ p hp).1 (hQ p hp).2 (hg p).1))
  have hleaves : ∀ q ∈ L, q.Prime ∧ ∃ e, q+1=2^e := by
    intro q hq
    obtain ⟨hQq,hgq⟩ := Finset.mem_filter.mp hq
    have hg1 : g q=1 := by
      by_contra hn
      obtain ⟨hprime,hodd,_⟩ := (hg q).2.2.1 hn
      exact hgq (closed q hQq (g q) hprime hodd (hg q).1)
    refine ⟨(hQ _ hQq).1, two_pow_of_no_odd_prime ?_⟩
    intro c hc hc2 hcd
    exact Finset.notMem_empty c ((hg q).2.1 hg1 c hc hc2 hcd)
  exact ⟨L,Finset.filter_subset ..,hleaves,path⟩

private theorem pure_bound (Q : Finset ℕ) (hp : ∀q∈Q,q.Prime ∧ q≠2 ∧ q≠3)
    (closed : ∀p∈Q,∀q,q.Prime → q≠2 → q∣p+1 → q∈Q)
    (unique : ∀q∈Q,∀p∈Q,∀r∈Q,q∣p+1 → q∣r+1 → p=r) :
    (∏p∈Q,(1+1/(p:ℚ)))≤3/2 := by
  classical
  let β (p : ℕ) : ℚ := ((p:ℚ)+1)/(p-1:ℚ)
  obtain ⟨L,sub,hleaves,path⟩ := forest_leaves Q (fun q h => ⟨(hp q h).1,(hp q h).2.1⟩) closed unique
  have late := leaf_bound (b:=3) (by decide) (by decide) (L.erase 7) (by
    intro q hq
    obtain ⟨ne,mem⟩ := mem_erase.mp hq
    obtain ⟨pr,e,eq⟩ := hleaves q mem
    refine ⟨pr,?_,e,eq⟩
    have nq := (hp q (sub mem)).2.2
    by_contra! low
    have four := mersenne_small pr eq (by norm_num at low; omega)
    norm_num at low
    omega)
  have bound : (∏q∈L,β q)≤(4/3:ℚ)*(32/29) := by
    by_cases seven : 7∈L
    · rw [←mul_prod_erase L β seven]
      rw [show β 7=(4/3:ℚ) by norm_num [β]]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      norm_num [β] at late ⊢
      exact late
    · rw [erase_eq_of_notMem seven] at late
      norm_num [β] at late ⊢
      linarith
  exact (path.trans bound).trans (by norm_num)

private theorem dyadic_is_one (x : ℚ) (hlo : 1/2<x) (hhi : x<2) {t k : ℕ}
    (eq : x*(2:ℚ)^k=2^t) : x=1 := by
  have pos : 0<(2:ℚ)^k := by positivity
  rcases lt_trichotomy k t with h|rfl|h
  · have h' := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (show k+1≤t by omega)
    rw [pow_succ,←eq] at h'
    nlinarith only [h',mul_lt_mul_of_pos_right hhi pos]
  · exact mul_right_cancel₀ pos.ne' (by simpa using eq : x*(2:ℚ)^k=1*2^k)
  · have h' := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (show t+1≤k by omega)
    rw [pow_succ] at h'
    nlinarith only [eq,h',mul_lt_mul_of_pos_right hlo pos]

set_option maxHeartbeats 1200000 in
private theorem family_budget {a k c extra : ℕ} (co : Odd c) (has3 : 3∣c) {Q : Finset ℕ} (hQ : ∀ q∈Q,q.Prime ∧ q≠2 ∧ ¬q∣c)
    (divides : (2^a+1)*extra*(∏ q∈Q,(q+1))∣2^k*c*(∏ q∈Q,q))
    {ι : Type*} [DecidableEq ι] (I : Finset ι) (C : ι→ℕ)
    (src : (∏ i∈I,C i) ∣ 2^a+1)
    (impossible : ∀ i∈I, ∀ (T : Finset ℕ), (∀p∈T,p.Prime ∧ p≠2 ∧ p≠3) →
      (∀p∈T,∀q,q.Prime → q≠2 → q∣p+1 → q∈T) →
      (∀q∈T,∀p∈T,∀r∈T,q∣p+1 → q∣r+1 → p=r) →
      ∀t:ℕ, C i*(∏p∈T,(p+1))=2^t*(∏p∈T,p) → False) :
    I.card ≤ ArithmeticFunction.cardFactors c := by
  classical
  obtain ⟨w,hw⟩ := divides
  let K := extra*w
  have E : (2^a+1)*K*(∏q∈Q,(q+1))=2^k*c*(∏q∈Q,q) := by rw [hw]; dsimp [K]; ring
  have pair (q : ℕ) (hq : q∈Q) := And.intro (hQ q hq).1 (hQ q hq).2.1
  have cnz := co.pos.ne'
  have kernel : ∀ q : ℕ, q.Prime → q∣c → q∈c.primeFactors :=
    fun q pr d => Nat.mem_primeFactors.mpr ⟨pr,d,cnz⟩
  have off {q : ℕ} (h : ¬q∣c) : q∉c.primeFactors := fun hq => h (Nat.dvd_of_mem_primeFactors hq)
  obtain ⟨child,root,uni,sep,sq,_,_,_⟩ := Generic.facts pair kernel E
  have unique (q : ℕ) (hq : q∈Q) := uni q (hQ q hq).1 (hQ q hq).2.1 (off (hQ q hq).2.2)
  have separ (q : ℕ) (hq : q∈Q) := sep q (hQ q hq).1 (hQ q hq).2.1 (off (hQ q hq).2.2)
  have divis (i : ι) (hi : i∈I) := (dvd_prod_of_mem C hi).trans src
  have groups (i : ι) (hi : i∈I) := component_set (P:=Q) (D:=1) (divis i hi) unique separ
    (fun q hq h => False.elim ((hQ q hq).1.not_dvd_one h))
    (fun q hq h => False.elim ((hQ q hq).1.not_dvd_one h))
  choose! T sub roots edge _ inc using groups
  let X (i : ι) := C i * ∏ p∈T i,(p+1)
  have dis : ∀ i∈I,∀ j∈I,i≠j → Disjoint (T i) (T j) := by
    intro i hi j hj ne
    rw [Finset.disjoint_iff_inter_eq_empty]
    by_contra bad
    let U := T i ∩ T j
    have non : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr bad
    let q := U.max' non
    obtain ⟨qi,qj⟩ := mem_inter.mp (U.max'_mem non)
    have hq := sub i hi qi
    rcases inc i hi q qi with d|⟨p,pi,dp⟩
    · have s := d.trans (divis i hi)
      have dj := (roots j hj q hq s).mp qj
      have both : ({i,j}:Finset ι) ⊆ I := insert_subset hi (singleton_subset_iff.mpr hj)
      have dv := prod_dvd_prod_of_subset {i,j} I C both
      rw [prod_pair ne] at dv
      exact sq q (hQ q hq).1 (hQ q hq).2.1 (off (hQ q hq).2.2) ((mul_dvd_mul d dj).trans (dv.trans src))
    · have hp := sub i hi pi
      have pj := (edge j hj q hq p hp dp).mp qj
      have ple := U.le_max' p (mem_inter.mpr ⟨pi,pj⟩)
      have ge := two_mul_le (hQ q hq).1 (hQ q hq).2.1 (hQ p hp).1 (hQ p hp).2.1 dp
      have := (hQ q hq).1.two_le
      change p≤q at ple
      omega
  have unite : I.biUnion T ⊆ Q := by intro p hp; obtain ⟨i,hi,ht⟩ := mem_biUnion.mp hp; exact sub i hi ht
  let G := (2^a+1)*K*(∏ p∈Q,(p+1))
  have all : (∏ i∈I,X i) ∣ G := by
    simp only [X,prod_mul_distrib]
    rw [←prod_biUnion (fun i hi j hj ne => dis i hi j hj ne)]
    exact mul_dvd_mul (src.trans (dvd_mul_right ..)) (prod_dvd_prod_of_subset _ _ _ unite)
  have Gpos : 0<G := by dsimp only [G]; rw [E]; exact Nat.mul_pos (Nat.mul_pos (by positivity) co.pos) (prod_pos (fun q h => (hQ q h).1.pos))
  have prodpos := Nat.pos_of_dvd_of_pos all Gpos
  have xpos (i : ι) (hi : i∈I) := Nat.pos_of_dvd_of_pos (dvd_prod_of_mem X hi) prodpos
  have hit (i : ι) (hi : i∈I) : ∃ r : ℕ, r.Prime ∧ r∣c ∧ r∣X i := by
    by_contra! none
    have corefree {q : ℕ} (pr : q.Prime) (dvd : q∣X i) : ¬q∣c :=
      fun dc => none q pr dc dvd
    have entries (q : ℕ) (h : q∈T i) : q.Prime ∧ q≠2 ∧ q≠3 := by
      obtain ⟨pr,ne,nd⟩ := hQ q (sub i hi h)
      exact ⟨pr,ne,fun eq => nd (eq ▸ has3)⟩
    have updiv {p q : ℕ} (hp : p∈T i) (dq : q∣p+1) : q∣X i :=
      (dq.trans (dvd_prod_of_mem (fun z : ℕ => z+1) hp)).mul_left (C i)
    have subX := (dvd_prod_of_mem X hi).trans all
    have support (q : ℕ) (pr : q.Prime) (n2 : q≠2) (_n3 : q≠3) : q∣X i ↔ q∈T i := by
      constructor
      · intro hd
        have no := off (corefree pr hd)
        rcases pr.dvd_mul.mp hd with hd|dp
        · have hs := hd.trans (divis i hi)
          exact (roots i hi q (root q pr n2 no hs) hs).mpr hd
        · obtain ⟨r,hr,dr⟩ := (pr.prime.dvd_finsetProd_iff _).mp dp
          exact (edge i hi q (child q pr n2 no r (sub i hi hr) dr) r (sub i hi hr) dr).mpr hr
      · intro hq
        rcases inc i hi q hq with ds|⟨r,hr,dr⟩
        · exact ds.mul_right _
        · exact updiv hr dr
    have EQ := component_factor_all (xpos i hi).ne' entries support
      (fun q hq hd => Generic.S_sq pair kernel E (hQ q (sub i hi hq)).1 (hQ q (sub i hi hq)).2.1
        (off (hQ q (sub i hi hq)).2.2) ((show q*q∣X i by simpa [pow_two] using hd).trans subX))
    have z : (X i).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd
      (none 3 Nat.prime_three has3)
    rw [z,pow_zero,mul_one] at EQ
    refine impossible i hi (T i) entries ?_ ?_ _ EQ
    · intro p hp q pr h2 d
      have hq := child q pr h2 (off (corefree pr (updiv hp d))) p (sub i hi hp) d
      exact (edge i hi q hq p (sub i hi hp) d).mpr hp
    · exact fun q hq p hp r hr => unique q (sub i hi hq) p (sub i hi hp) r (sub i hi hr)
  choose! r prime core pay using hit
  let R := ∏i∈I,r i
  have payR : R∣G := (prod_dvd_prod_of_dvd (fun i => r i) X pay).trans all
  have two : R.Coprime (2^k) := Nat.Coprime.prod_left fun i hi =>
    ((prime i hi).coprime_iff_not_dvd.mpr (fun d => (Nat.not_even_iff_odd.mpr co)
      (even_iff_two_dvd.mpr (((Nat.prime_dvd_prime_iff_eq (prime i hi) Nat.prime_two).mp d) ▸ core i hi)))).pow_right _
  have ordinary : R.Coprime (∏p∈Q,p) := Nat.Coprime.prod_left fun i hi =>
    Nat.Coprime.prod_right fun q hq => (Nat.coprime_primes (prime i hi) (hQ q hq).1).mpr
      (fun eq => (hQ q hq).2.2 (eq ▸ core i hi))
  change R∣(2^a+1)*K*(∏p∈Q,(p+1)) at payR
  rw [E] at payR
  have dv := two.dvd_of_dvd_mul_left (ordinary.dvd_of_dvd_mul_right payR)
  have count (F : Finset ι) (hf : F ⊆ I) :
      ArithmeticFunction.cardFactors (∏i∈F,r i)=F.card := by
    induction F using Finset.induction_on with
    | empty => simp
    | @insert i F hi ih =>
      have ii := hf (mem_insert_self i F)
      have sub : F⊆I := fun j h => hf (mem_insert_of_mem h)
      rw [prod_insert hi,ArithmeticFunction.cardFactors_mul (prime i ii).ne_zero
        (prod_pos (fun j h => (prime j (sub h)).pos)).ne',
        ArithmeticFunction.cardFactors_apply_prime (prime i ii),ih sub,card_insert_of_notMem hi]
      omega
  obtain ⟨z,hz⟩ := dv
  have pn : R ≠ 0 := (prod_pos (fun i hi => (prime i hi).pos)).ne'
  have zn : z ≠ 0 := fun eq => cnz (by simpa [eq] using hz)
  have quota := ArithmeticFunction.cardFactors_mul pn zn
  rw [←hz,show ArithmeticFunction.cardFactors R=I.card from count I (Subset.rfl)] at quota
  omega



noncomputable def factor (d : ℕ) := ((Polynomial.cyclotomic d ℤ).eval (-4)).natAbs

private theorem product_pair {p q : ℕ} (pp : p.Prime) (pq : q.Prime) (hp : Odd p) (hq : Odd q) (ne : p≠q) :
    factor (p*q)*(4^p+1)*(4^q+1) = 5*(4^(p*q)+1) := by
  classical
  have pn := pp.ne_one
  have qn := pq.ne_one
  have gp : p<p*q := by simpa using Nat.mul_lt_mul_of_pos_left pq.one_lt pp.pos
  have gq : q<p*q := by simpa using Nat.mul_lt_mul_of_pos_right pp.one_lt pq.pos
  have g1 : 1<p*q := pp.one_lt.trans gp
  have seteq : ({1,p,q,p*q} : Finset ℕ) = (p*q).divisors := by
    apply eq_of_subset_of_card_le
    · intro t ht
      simp only [mem_insert,mem_singleton] at ht
      apply Nat.mem_divisors.mpr
      refine ⟨?_,by positivity⟩
      rcases ht with rfl|rfl|rfl|rfl
      · exact one_dvd _
      · exact dvd_mul_right ..
      · exact dvd_mul_left ..
      · exact dvd_refl _
    · rw [((Nat.coprime_primes pp pq).mpr ne).card_divisors_mul,pp.divisors,pq.divisors]
      simp [pn.symm,qn.symm,g1.ne,gp.ne,gq.ne,ne]
  have b1 : factor 1=5 := by norm_num [factor,Polynomial.cyclotomic_one]
  have p1 := SquarefreeBlocks.blocks_product hp
  have q1 := SquarefreeBlocks.blocks_product hq
  change (∏i∈p.divisors,factor i)=4^p+1 at p1
  change (∏i∈q.divisors,factor i)=4^q+1 at q1
  simp [pp.divisors,pn.symm,b1] at p1
  simp [pq.divisors,qn.symm,b1] at q1
  have both := SquarefreeBlocks.blocks_product (hp.mul hq)
  change (∏i∈(p*q).divisors,factor i)=4^(p*q)+1 at both
  rw [←seteq] at both
  simp [pn.symm,qn.symm,g1.ne,gp.ne,gq.ne,ne,b1] at both
  rw [←p1,←q1,←both]; ring

private theorem pair_charged {p q t : ℕ} (pp : p.Prime) (pq : q.Prime) (op : Odd p) (oq : Odd q) (ne : p≠q)
    (T : Finset ℕ) (pr : ∀ q∈T, q.Prime ∧ q≠2 ∧ q≠3)
    (closed : ∀ p∈T,∀ q,q.Prime → q≠2 → q∣p+1 → q∈T)
    (unique : ∀ q∈T,∀ p∈T,∀ r∈T,q∣p+1 → q∣r+1 → p=r)
    (eq : factor (p*q)*(∏ p∈T,(p+1)) = 2^t*(∏ p∈T,p)) : False := by
  let A := ∏p∈T,(1+1/(p:ℚ))
  have low : 1≤A := one_le_prod (fun _ _ => le_add_of_nonneg_right (by positivity))
  have hi : A≤3/2 := pure_bound T pr closed unique
  have hp0 := pp.two_le
  have hq0 := pq.two_le
  have hpo := Nat.odd_iff.mp op
  have hqo := Nat.odd_iff.mp oq
  have mexp : 3≤p*q := (show 3≤p by omega).trans (Nat.le_mul_of_pos_right p pq.pos)
  let x := (4:ℚ)^p
  let y := (4:ℚ)^q
  let z := (4:ℚ)^(p*q)
  let C : ℚ := factor (p*q)
  let F := C*x*y/(4*z)
  have size (v : ℕ) (h : 3≤v) : (64:ℚ)≤4^v := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤4) h
  have hx : 64≤x := size p (by omega)
  have hy : 64≤y := size q (by omega)
  have hz : 64≤z := size _ mexp
  have eqC : C*(x+1)*(y+1)=5*(z+1) := by
    dsimp only [C,x,y,z]; exact_mod_cast product_pair pp pq op oq ne
  have norm : F*((1+1/x)*(1+1/y))=(5/4)*(1+1/z) := by
    dsimp only [F]; field_simp [show x≠0 by linarith,show y≠0 by linarith,show z≠0 by linarith]; linarith [eqC]
  have corr (s : ℚ) (hs : 64 ≤ s) : 1≤1+1/s ∧ 1+1/s≤65/64 := by
    have po : 0<s := by linarith
    constructor
    · exact le_add_of_nonneg_right (by positivity)
    · linarith [one_div_le_one_div_of_le (by norm_num : (0:ℚ)<64) hs]
  have ub := mul_le_mul (corr x hx).2 (corr y hy).2 (by linarith [(corr y hy).1]) (by norm_num : (0:ℚ)≤65/64)
  have lb := one_le_mul_of_one_le_of_one_le (corr x hx).1 (corr y hy).1
  have up : F<4/3 := by
    by_contra! bad
    nlinarith only [norm,(corr z hz).2,mul_le_mul bad lb (by norm_num : (0:ℚ)≤1) (by linarith : 0≤F)]
  have dn : 1<F := by
    by_contra! bad
    nlinarith only [norm,(corr z hz).1,mul_le_mul_of_nonneg_right bad (by linarith : 0≤(1+1/x)*(1+1/y)),ub]
  have raw : A*C=(2:ℚ)^t := by
    have prodpos : (0:ℚ)<((∏p∈T,p : ℕ):ℚ) := by exact_mod_cast prod_pos (fun p h => (pr p h).1.pos)
    dsimp [A]; rw [abundance (fun p h => (pr p h).1),div_mul_eq_mul_div]
    apply (div_eq_iff prodpos.ne').mpr
    rw [mul_comm _ C]; dsimp only [C]; exact_mod_cast eq
  have power : (A*F)*(2:ℚ)^(2+2*(p*q))=2^(t+2*p+2*q) := by
    have p4 (n : ℕ) : (2:ℚ)^(2*n)=4^n := by rw [pow_mul]; norm_num
    simp only [pow_add,p4,show (2:ℚ)^2=4 by norm_num]
    change A*F*(4*z)=(2:ℚ)^t*x*y
    rw [←raw]; dsimp only [F]; field_simp [show z≠0 by linarith]
  have above : 1<A*F := by nlinarith only [mul_lt_mul_of_pos_left dn (by linarith : 0<A),low]
  have below : A*F<2 := by nlinarith only [mul_lt_mul_of_pos_left up (by linarith : 0<A),hi]
  exact above.ne' (dyadic_is_one _ (by linarith) below power)

private theorem remove_three {a c : ℕ} (hc : Odd c) (ha : 0<a) (S : Finset ℕ)
    (pr : ∀p∈S,p.Prime ∧ ¬p∣2^a*c)
    (bal : (∏p∈(2^a*c).primeFactors,(1+p^(2^a*c).factorization p))*(∏p∈S,(1+p))=2*(2^a*c)*(∏p∈S,p)) :
    (∀q∈S.erase 3,q.Prime ∧ q≠2 ∧ ¬q∣3*c) ∧
    (2^a+1)*1*(∏q∈S.erase 3,(q+1)) ∣ 2^(a+1)*(3*c)*(∏q∈S.erase 3,q) := by
  classical
  constructor
  · intro q hq
    obtain ⟨n3,qS⟩ := mem_erase.mp hq
    obtain ⟨pp,off⟩ := pr q qS
    exact ⟨pp,fun e => off (e ▸ (dvd_pow_self 2 ha.ne').mul_right c),fun d =>
      (pp.dvd_mul.mp d).elim (fun dv => n3 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).mp dv))
        (fun dv => off (dv.mul_left _))⟩
  · let U := ∏p∈c.primeFactors,(1+p^c.factorization p)
    rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3.sigma_power_two_times ha hc] at bal
    have h : (2^a+1)*U*(∏q∈S,(q+1))=2*(2^a*c)*(∏q∈S,q) := by simpa only [U,Nat.add_comm 1] using bal
    have nsub := prod_dvd_prod_of_subset (S.erase 3) S (fun q : ℕ => q+1) (erase_subset ..)
    have d : (2^a+1)*1*(∏q∈S.erase 3,(q+1)) ∣ (2^a+1)*U*(∏q∈S,(q+1)) :=
      mul_dvd_mul (mul_dvd_mul_left _ (one_dvd U)) nsub
    rw [h] at d
    apply d.trans
    have den : (∏q∈S,q) ∣ 3*(∏q∈S.erase 3,q) := by
      by_cases mem : 3∈S
      · rw [mul_prod_erase S (fun q : ℕ => q) mem]
      · rw [erase_eq_of_notMem mem]; exact dvd_mul_left ..
    convert mul_dvd_mul_left (2*(2^a*c)) den using 1 <;> first | rfl | (rw [pow_succ]; ring)

end EvenIndexRanks

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H3_R1.H1 := by
  classical
  intro c hc _
  refine ⟨2^(ArithmeticFunction.cardFactors (3*c)+1),?_⟩
  intro a S
  dsimp only
  intro high _ _ pr bal mod4 _ _
  let m := a/2
  have odd : Odd m := Nat.odd_iff.mpr (by dsimp [m]; omega)
  have idx : a=2*m := by dsimp [m]; omega
  have co : Odd (3*c) := (by decide : Odd 3).mul hc
  obtain ⟨good,full⟩ := EvenIndexRanks.remove_three hc (by omega : 0<a) S pr bal
  apply Nat.pow_le_pow_right (by decide)
  change m.primeFactors.card≤_
  by_cases non : m.primeFactors.Nonempty
  · obtain ⟨p,hp⟩ := non
    let I := m.primeFactors.erase p
    let C := fun q : ℕ => EvenIndexRanks.factor (p*q)
    have pp := Nat.prime_of_mem_primeFactors hp
    have od (q : ℕ) (hq : q∈m.primeFactors) := odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq)
    have sub : I.image (fun q => p*q) ⊆ m.divisors := by
      intro z hz
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hq
      exact Nat.mem_divisors.mpr ⟨Nat.Prime.dvd_mul_of_dvd_ne ne.symm pp (Nat.prime_of_mem_primeFactors mem)
        (Nat.dvd_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors mem),odd.pos.ne'⟩
    have inj : Set.InjOn (fun q : ℕ => p*q) I := fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left pp.pos h
    have src : (∏q∈I,C q) ∣ 2^a+1 := by
      have prod := SquarefreeBlocks.blocks_product odd
      change (∏d∈m.divisors,EvenIndexRanks.factor d)=_ at prod
      rw [idx,pow_mul,show (2:ℕ)^2=4 by decide,←prod]
      dsimp only [C]
      rw [←Finset.prod_image (f:=EvenIndexRanks.factor) inj]
      exact Finset.prod_dvd_prod_of_subset _ _ _ sub
    have bound := EvenIndexRanks.family_budget co (dvd_mul_right ..) good full I C src (by
      intro q hq T prim closed uniq t value
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hq
      exact EvenIndexRanks.pair_charged pp (Nat.prime_of_mem_primeFactors mem) (od p hp) (od q mem) ne.symm
        T prim closed uniq value)
    have cnt : I.card+1=m.primeFactors.card := Finset.card_erase_add_one hp
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp non]
