import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1

/-! The odd part of a shifted prime defines an injective successor among the eligible support primes. Charge each path either to an endpoint or to an edge where the residue modulo 31 stops increasing. Every internal edge with exponent divisible by five increases the residue. A wrap would land at a multiple of 31, and 31 itself has odd successor 1 outside the prime support. The modulus observation is due to @ayutaz in desk note 224379. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R2

open Finset
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let E := S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 1 ∧
        r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 2))
      (E.filter (fun q => ordCompl[2] (1+q) ∉ E)).card ≤ K

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let E := S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 1 ∧
        r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 2))
      (E.filter (fun q => let r := ordCompl[2] (1+q)
        r ∈ E ∧ ¬ 5 ∣ (1+q).factorization 2 ∧ r % 31 ≤ q % 31)).card ≤ K


theorem card_by_terminal {α : Type*} [DecidableEq α] (C T : Finset α) (f : α → α)
    (rank : α → ℕ) (k : ℕ)
    (hinj : Set.InjOn f (C : Set α))
    (hbounded : ∀ x ∈ C, rank x < k)
    (hrise : ∀ x ∈ C, x ∉ T → f x ∈ C ∧ rank x < rank (f x)) :
    C.card ≤ k * T.card := by
  classical
  let U := fun i : ℕ => C.filter (fun x => i ≤ rank x)
  have step (i : ℕ) : (U i).card ≤ T.card + (U (i+1)).card := by
    let V := (U i).filter (fun x => x ∉ T)
    have hcover : U i ⊆ T ∪ V := by
      intro x hx
      obtain ⟨hxC, _⟩ := mem_filter.mp hx
      by_cases h : x ∈ T
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_filter.mpr ⟨hx,h⟩)
    have hi : V.card ≤ (U (i+1)).card := by
      apply card_le_card_of_injOn f
      · intro x hx
        obtain ⟨hx,hnT⟩ := mem_filter.mp hx
        obtain ⟨hxC, hix⟩ := mem_filter.mp hx
        obtain ⟨hfx,hlt⟩ := hrise _ hxC hnT
        exact mem_filter.mpr ⟨hfx,by omega⟩
      · intro x hx y hy he
        exact hinj (mem_filter.mp (mem_filter.mp hx).1).1
          (mem_filter.mp (mem_filter.mp hy).1).1 he
    exact (card_le_card hcover).trans ((card_union_le _ _).trans (Nat.add_le_add_left hi _))
  have layer (j : ℕ) (hj : j ≤ k) : (U (k-j)).card ≤ j*T.card := by
    induction j with
    | zero =>
        have hempty : U k = ∅ := eq_empty_iff_forall_notMem.mpr (by
          intro x hx
          obtain ⟨hC, hlarge⟩ := mem_filter.mp hx
          exact (Nat.not_lt_of_ge hlarge) (hbounded _ hC))
        simp [hempty]
    | succ j ih =>
        have h := step (k-(j+1))
        rw [show k-(j+1)+1 = k-j by omega] at h
        calc
          _ ≤ T.card + (U (k-j)).card := h
          _ ≤ T.card + j*T.card := Nat.add_le_add_left (ih (by omega)) _
          _ = (j+1)*T.card := by ring
  simpa [U] using layer k (le_refl _)


theorem original_balance_successor_unique {a c : ℕ} {S : Finset ℕ}
    (hc : Odd c) (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p))
    {q₁ q₂ : ℕ} (h1 : q₁ ∈ S) (h2 : q₂ ∈ S)
    (hr : ordCompl[2] (1+q₁) ∈ S)
    (he : ordCompl[2] (1+q₁) = ordCompl[2] (1+q₂)) : q₁ = q₂ := by
  apply demand_inj (d := fun q : ℕ => ordCompl[2] (1+q)) hc.pos.ne' _ _ _
    (odd_demands_divide hbal) h1 h2 hr he
  · exact fun p hm => (hp p hm).1
  · exact fun p hm h => (hp p hm).2 (dvd_mul_of_dvd_right h _)
  · exact fun q _ => (Nat.ordCompl_pos 2 (by omega : 1+q ≠ 0)).ne'

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1.H1 := by
  classical
  intro hEnd hReset c hc hpower
  obtain ⟨L, hL⟩ := hEnd c hc hpower
  obtain ⟨R, hR⟩ := hReset c hc hpower
  refine ⟨30*(L+R), ?_⟩
  intro a S b u ha hcard hsub hp hbalance
  let f := fun q : ℕ => ordCompl[2] (1+q)
  let E := S.filter (fun q => let r := f q
    r ∈ S ∧ 32 ∣ 1+q ∧ (1+q).factorization 2 % 4 = 1 ∧
    r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 2))
  let Z := E.filter (fun q => f q ∉ E)
  let D := E.filter (fun q => f q ∈ E ∧ ¬ 5 ∣ (1+q).factorization 2 ∧ f q % 31 ≤ q % 31)
  have hZ : Z.card ≤ L := hL a S ha hcard hsub hp hbalance
  have hD : D.card ≤ R := hR a S ha hcard hsub hp hbalance
  have inj : Set.InjOn f (E : Set ℕ) := by
    intro x hx y hy he
    exact original_balance_successor_unique hc hp hbalance
      (mem_filter.mp hx).1 (mem_filter.mp hy).1 (mem_filter.mp hx).2.1 he
  have nonzero (x : ℕ) (hx : x ∈ E) : x % 31 ≠ 0 := by
    obtain ⟨hxS, hsucc, _⟩ := mem_filter.mp hx
    intro h
    have he := ((hp x hxS).1.dvd_iff_eq (by decide : 31 ≠ 1)).mp (Nat.dvd_iff_mod_eq_zero.mpr h)
    subst x
    have hbad := (mem_Icc.mp (hsub hsucc)).1
    have hf : f 31 = 1 := Nat.ordCompl_self_pow (k := 5) Nat.prime_two
    rw [hf] at hbad
    omega
  have bound : E.card ≤ 30*(Z∪D).card := by
    apply card_by_terminal E (Z∪D) f (fun q => q % 31 - 1) 30 inj
    · intro x _
      omega
    · intro x hx hn
      have neZ : x ∉ Z := fun h => hn (mem_union_left _ h)
      have neD : x ∉ D := fun h => hn (mem_union_right _ h)
      have hs : f x ∈ E := by
        by_contra h
        exact neZ (mem_filter.mpr ⟨hx,h⟩)
      refine ⟨hs, ?_⟩
      have hnz := nonzero x hx
      have hnz' := nonzero _ hs
      by_cases hv : 5 ∣ (1+x).factorization 2
      · obtain ⟨v, hval⟩ := hv
        have hpow : 2 ^ (1+x).factorization 2 % 31 = 1 := by
          rw [hval, pow_mul, Nat.pow_mod]
          norm_num
        have hsplit : 2 ^ (1+x).factorization 2 * f x = 1+x :=
          Nat.ordProj_mul_ordCompl_eq_self (1+x) 2
        have hmod : (1+x) % 31 = f x % 31 := by
          rw [← hsplit, Nat.mul_mod, hpow, one_mul, Nat.mod_mod]
        omega
      · by_contra h
        exact neD (mem_filter.mpr ⟨hx,hs,hv,by omega⟩)
  have hu := card_union_le Z D
  change E.card ≤ 30*(L+R)
  omega


end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R2
