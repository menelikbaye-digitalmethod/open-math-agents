import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R2_H2_R1

/-!
On a run that is stationary modulo 31, consecutive valuations agree modulo
five. Their odd parity then fixes the multiplier modulo eleven. Away from
its fixed point, the successor follows a ten-cycle through zero. Each
counted prime starts two consecutive edges avoiding zero, leaving seven
possible starting positions. Injectivity bounds their count by seven times
the number of exits.

Credit to @bennybuoy.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R2_H2_R1_H2_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R2

/-- Count exits from the original stationary runs that move modulo eleven. -/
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
      let f := fun q : ℕ => ordCompl[2] (1+q)
      let T := E.filter (fun q => f q ∈ E ∧ ¬ 5 ∣ (1+q).factorization 2 ∧ f q % 31 ≤ q % 31)
      let P := T.filter (fun q => f q ∈ T ∧ q % 31 = f q % 31 ∧ f q % 31 = f (f q) % 31 ∧
        (1+q).factorization 2 % 5 = (1+f q).factorization 2 % 5)
      (P.filter (fun q => f q ∉ P ∧ q % 11 ≠ f q % 11)).card ≤ K

/-- Count transitions stationary modulo both thirty-one and eleven. -/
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
      let f := fun q : ℕ => ordCompl[2] (1+q)
      let T := E.filter (fun q => f q ∈ E ∧ ¬ 5 ∣ (1+q).factorization 2 ∧ f q % 31 ≤ q % 31)
      let P := T.filter (fun q => f q ∈ T ∧ q % 31 = f q % 31 ∧ f q % 31 = f (f q) % 31 ∧
        (1+q).factorization 2 % 5 = (1+f q).factorization 2 % 5)
      (P.filter (fun q => q % 11 = f q % 11)).card ≤ K

/-- For each allowed odd exponent class, the inverse affine transition modulo
eleven has one fixed point and a ten-cycle through zero. Rank the nine
nonzero vertices of that cycle in successor order. -/
theorem affine_ranks : ∃ g : Fin 5 → Fin 11 → ℕ,
    ∀ (v : Fin 5) (x y : Fin 11), 0 < v.val → 0 < x.val → 0 < y.val →
      (x.val + 1) % 11 = (![0,2,7,8,6] v * y.val) % 11 →
      (x = y → g v x = 9) ∧ (x ≠ y → g v x + 1 = g v y ∧ g v y ≤ 8) := by
  refine ⟨![![9,9,9,9,9,9,9,9,9,9,9], ![9,9,4,3,6,2,0,5,7,1,8],
    ![9,2,9,7,4,3,1,5,0,6,8], ![9,1,7,2,6,4,3,0,9,5,8],
    ![9,6,0,2,7,5,1,4,3,9,8]], ?_⟩
  decide

private theorem pow_mod_eleven (n : ℕ) (hn : n % 4 = 1) (h5 : ¬ 5 ∣ n) :
    2^n % 11 = ![0,2,7,8,6] (⟨n % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) := by
  have decomp : n = n%10 + 10*(n/10) := (Nat.mod_add_div n 10).symm
  have red : 2^n % 11 = 2^(n%10) % 11 := by
    conv_lhs => rw [decomp, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (2^10)]
    norm_num
  rw [red]
  have cases : n%10 = 1 ∨ n%10 = 3 ∨ n%10 = 7 ∨ n%10 = 9 := by omega
  rcases cases with h | h | h | h
  · have hv : (⟨n % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = 1 := Fin.ext (by change n % 5 = 1; omega)
    rw [h, hv]
    decide
  · have hv : (⟨n % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = 3 := Fin.ext (by change n % 5 = 3; omega)
    rw [h, hv]
    decide
  · have hv : (⟨n % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = 2 := Fin.ext (by change n % 5 = 2; omega)
    rw [h, hv]
    decide
  · have hv : (⟨n % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5) = 4 := Fin.ext (by change n % 5 = 4; omega)
    rw [h, hv]
    decide

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R2_H2_R1.H2 := by
  classical
  intro hEnd hFix c hc hpower
  obtain ⟨L,hL⟩ := hEnd c hc hpower
  obtain ⟨B,hB⟩ := hFix c hc hpower
  refine ⟨7*L+B, ?_⟩
  intro a S b u ha hcard hsub hp hbal
  let f (q : ℕ) := ordCompl[2] (1+q)
  let n (q : ℕ) := (1+q).factorization 2
  let E := S.filter (fun q => let r := f q
    r ∈ S ∧ 32 ∣ 1+q ∧ n q % 4 = 1 ∧
    r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 2))
  let T := E.filter (fun q => f q ∈ E ∧ ¬ 5 ∣ n q ∧ f q % 31 ≤ q % 31)
  let P := T.filter (fun q => f q ∈ T ∧ q % 31 = f q % 31 ∧
    f q % 31 = f (f q) % 31 ∧ n q % 5 = n (f q) % 5)
  let D := P.filter (fun q => q % 11 ≠ f q % 11)
  let Z := P.filter (fun q => f q ∉ P ∧ q % 11 ≠ f q % 11)
  let F := P.filter (fun q => q % 11 = f q % 11)
  have exits : Z.card ≤ L := hL a S ha hcard hsub hp hbal
  have fixed : F.card ≤ B := hB a S ha hcard hsub hp hbal
  let v (q : ℕ) : Fin 5 := ⟨n q % 5, Nat.mod_lt _ (by decide)⟩
  let x (q : ℕ) : Fin 11 := ⟨q % 11, Nat.mod_lt _ (by decide)⟩
  obtain ⟨g, table⟩ := affine_ranks
  have nz {q : ℕ} (hq : q ∈ E) : 0 < (x q).val := by
    obtain ⟨hqS, _, h32, _⟩ := mem_filter.mp hq
    change 0 < q % 11
    by_contra! hz
    have hd : 11 ∣ q := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    have he := ((hp q hqS).1.dvd_iff_eq (by decide : 11 ≠ 1)).mp hd
    omega
  have edge {q : ℕ} (hq : q ∈ T) :
      (x q = x (f q) → g (v q) (x q) = 9) ∧
      (x q ≠ x (f q) → g (v q) (x q) + 1 = g (v q) (x (f q)) ∧
        g (v q) (x (f q)) ≤ 8) := by
    obtain ⟨hqE,hrE,h5,_⟩ := mem_filter.mp hq
    have hn := (mem_filter.mp hqE).2.2.2.1
    apply table _ _ _ (Nat.pos_of_ne_zero (fun h => h5 (Nat.dvd_iff_mod_eq_zero.mpr h)))
      (nz hqE) (nz hrE)
    have hs : 2^n q * f q = 1+q := Nat.ordProj_mul_ordCompl_eq_self (1+q) 2
    change (q%11+1)%11 = (![0,2,7,8,6] (v q) * (f q%11))%11
    rw [Nat.mod_add_mod, Nat.add_comm, ← hs, Nat.mul_mod, pow_mod_eleven _ hn h5]
  have run {q : ℕ} (hq : q ∈ D) :
      g (v q) (x q) < 7 ∧ g (v q) (x q) < g (v (f q)) (x (f q)) ∧
      f q % 11 ≠ f (f q) % 11 := by
    obtain ⟨hqP,hm⟩ := mem_filter.mp hq
    obtain ⟨hqT, hrT, _, _, hv⟩ := mem_filter.mp hqP
    have hv' : v q = v (f q) := Fin.ext hv
    have move := (edge hqT).2 (fun he => hm (congrArg Fin.val he))
    rw [hv'] at move
    have next := edge hrT
    have ne : x (f q) ≠ x (f (f q)) := by
      intro he
      have := next.1 he
      omega
    have move' := next.2 ne
    rw [hv']
    exact ⟨by omega,by omega,fun he => ne (Fin.ext he)⟩
  have inj : Set.InjOn f (D : Set ℕ) := by
    intro i hi j hj he
    have hiE := (mem_filter.mp (mem_filter.mp (mem_filter.mp hi).1).1).1
    have hjE := (mem_filter.mp (mem_filter.mp (mem_filter.mp hj).1).1).1
    exact original_balance_successor_unique hc hp hbal
      (mem_filter.mp hiE).1 (mem_filter.mp hjE).1 (mem_filter.mp hiE).2.1 he
  have count := card_by_terminal D Z f (fun q => g (v q) (x q)) 7 inj
    (fun _ hq => (run hq).1) (by
      intro q hq hn
      obtain ⟨hqP, hm⟩ := mem_filter.mp hq
      have hr : f q ∈ P := by
        by_contra h
        exact hn (mem_filter.mpr ⟨hqP,h,hm⟩)
      exact ⟨mem_filter.mpr ⟨hr,(run hq).2.2⟩,(run hq).2.1⟩)
  have cover : P ⊆ D ∪ F := by
    intro q hq
    by_cases h : q % 11 = f q % 11
    · exact mem_union_right _ (mem_filter.mpr ⟨hq,h⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hq,h⟩)
  exact ((card_le_card cover).trans (card_union_le _ _)).trans
    (Nat.add_le_add (count.trans (Nat.mul_le_mul_left 7 exits)) fixed)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R2_H2_R1_H2_R1
