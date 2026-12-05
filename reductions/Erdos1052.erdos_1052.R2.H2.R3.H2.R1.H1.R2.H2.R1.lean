import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R2

/-! Count weakly descending residue runs using the four nonidentity powers of two
modulo 31. The finite rank charges at most ten vertices per exit and one per
repeated stationary transition. Credit: @Pixelstorm44. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R2_H2_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R2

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
      (T.filter (fun q => f q ∉ T)).card ≤ K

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
      (T.filter (fun q => f q ∈ T ∧ q % 31 = f q % 31 ∧ f q % 31 = f (f q) % 31 ∧
        (1+q).factorization 2 % 5 = (1+f q).factorization 2 % 5)).card ≤ K

/-- A finite height certificate for the graph of allowed residues. A loop has
one extra unit of height over every strictly descending exit at that residue. -/
theorem residue_heights : ∃ g : Fin 31 → ℕ, (∀ x, g x ≤ 10) ∧
    ∀ (x y : Fin 31) (v : Fin 5), 0 < v.val → 0 < y.val → y.val ≤ x.val →
      (x.val+1)%31 = (2^v.val*y.val)%31 →
      (x = y → 0 < g x ∧
        ∀ w : Fin 5, 0 < w.val → (x.val+1)%31 = (2^w.val*x.val)%31 → v = w) ∧
      (x ≠ y → g y + 1 ≤ g x ∧
        ((∃ w : Fin 5, 0 < w.val ∧ (x.val+1)%31 = (2^w.val*x.val)%31) →
          g y + 1 < g x)) := by
  refine ⟨![0,1,0,2,0,3,0,2,4,5,0,3,4,3,0,5,5,6,3,6,4,5,6,7,7,7,8,8,9,10,0], ?_⟩
  decide

/-- Sum the increasing ranks over the internal edges of an injective successor. -/
theorem run_accounting (T : Finset ℕ) (f h : ℕ → ℕ) (P : Finset ℕ)
    (hinj : Set.InjOn f (T : Set ℕ)) (hb : ∀ q ∈ T, h q ≤ 9)
    (hstep : ∀ q ∈ T, f q ∈ T → h q + (if q ∈ P then 0 else 1) ≤ h (f q)) :
    T.card ≤ 10 * (T.filter (fun q => f q ∉ T)).card + P.card := by
  classical
  let Z := T.filter (fun q => f q ∉ T)
  let I := T \ Z
  have hI : I ⊆ T := sdiff_subset
  have hZ : Z ⊆ T := filter_subset .. 
  have inside (q : ℕ) (hq : q ∈ I) : f q ∈ T := by
    by_contra h
    exact (mem_sdiff.mp hq).2 (mem_filter.mpr ⟨hI hq,h⟩)
  have dest : ∑ q ∈ I, h (f q) ≤ ∑ q ∈ T, h q := by
    rw [← sum_image (hinj.mono hI)]
    exact sum_le_sum_of_subset (image_subset_iff.mpr inside)
  have cost := sum_le_sum (fun q (hq : q ∈ I) => hstep q (hI hq) (inside q hq))
  rw [sum_add_distrib] at cost
  have missed : ∑ q ∈ I, (if q ∈ P then 0 else 1 : ℕ) = (I \ P).card := by
    simp [sum_ite, filter_notMem_eq_sdiff]
  rw [missed] at cost
  have part := sum_sdiff hZ (f := h)
  have exitCost : ∑ q ∈ Z, h q ≤ 9 * Z.card := by
    calc
      _ ≤ ∑ _ ∈ Z, 9 := sum_le_sum fun q hq => hb q (hZ hq)
      _ = _ := by simp [Nat.mul_comm]
  have hcover : I ⊆ (I \ P) ∪ P := by
    intro q hq
    by_cases h : q ∈ P
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hq,h⟩)
  have hi := (card_le_card hcover).trans (card_union_le _ _)
  have all := card_sdiff_add_card_eq_card hZ
  change (∑ q ∈ I, h q) + _ = _ at part
  change I.card + Z.card = T.card at all
  change T.card ≤ 10 * Z.card + P.card
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R2.H2 := by
  classical
  intro hEnd hFlat c hc hpower
  obtain ⟨L,hL⟩ := hEnd c hc hpower
  obtain ⟨B,hB⟩ := hFlat c hc hpower
  refine ⟨10*L+B, ?_⟩
  intro a S b u ha hcard hsub hp hbal
  let f := fun q : ℕ => ordCompl[2] (1+q)
  let E := S.filter (fun q => let r := f q
    r ∈ S ∧ 32 ∣ 1+q ∧ (1+q).factorization 2 % 4 = 1 ∧
    r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 2))
  let T := E.filter (fun q => f q ∈ E ∧ ¬ 5 ∣ (1+q).factorization 2 ∧ f q % 31 ≤ q % 31)
  let x (q : ℕ) : Fin 31 := ⟨q % 31, Nat.mod_lt _ (by decide)⟩
  let v (q : ℕ) : Fin 5 := ⟨(1+q).factorization 2 % 5, Nat.mod_lt _ (by decide)⟩
  let P := T.filter (fun q => f q ∈ T ∧ (x q).val = (x (f q)).val ∧
    (x (f q)).val = (x (f (f q))).val ∧ (v q).val = (v (f q)).val)
  have exits : (T.filter (fun q => f q ∉ T)).card ≤ L := hL a S ha hcard hsub hp hbal
  have stays : P.card ≤ B := hB a S ha hcard hsub hp hbal
  have inj : Set.InjOn f (T : Set ℕ) := by
    intro i hi j hj he
    have hiE := (mem_filter.mp hi).1
    have hjE := (mem_filter.mp hj).1
    exact original_balance_successor_unique hc hp hbal
      (mem_filter.mp hiE).1 (mem_filter.mp hjE).1 (mem_filter.mp hiE).2.1 he
  have nz (r : ℕ) (hr : r ∈ E) : 0 < (x r).val := by
    have h := mem_filter.mp hr
    by_contra! hz
    have hd : 31 ∣ r := Nat.dvd_iff_mod_eq_zero.mpr (by change r % 31 ≤ 0 at hz; omega)
    have he := ((hp _ h.1).1.dvd_iff_eq (by decide : 31 ≠ 1)).mp hd
    subst r
    have hf : f 31 = 1 := Nat.ordCompl_self_pow (k := 5) Nat.prime_two
    have hh := (mem_Icc.mp (hsub h.2.1)).1
    rw [hf] at hh
    omega
  have modStep (q : ℕ) : ((x q).val+1)%31 = (2^(v q).val*(x (f q)).val)%31 := by
    let n := (1+q).factorization 2
    have decomp : n = n%5 + 5*(n/5) := (Nat.mod_add_div n 5).symm
    have powred : 2^n%31 = 2^(n%5)%31 := by
      conv_lhs => rw [decomp, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (2^5)]
      norm_num
    have hs : 2^n * f q = 1+q := Nat.ordProj_mul_ordCompl_eq_self (1+q) 2
    change (q%31+1)%31 = (2^(n%5)*(f q%31))%31
    rw [Nat.mod_add_mod, Nat.mul_mod_mod, Nat.add_comm, ← hs, Nat.mul_mod, powred,
      ← Nat.mul_mod]
  obtain ⟨g,hg,table⟩ := residue_heights
  have vpos (q : ℕ) (hq : q ∈ T) : 0 < (v q).val :=
    Nat.pos_of_ne_zero fun h => (mem_filter.mp hq).2.2.1 (Nat.dvd_iff_mod_eq_zero.mpr h)
  have edge (q : ℕ) (hq : q ∈ T) := table (x q) (x (f q)) (v q) (vpos q hq)
    (nz _ (mem_filter.mp hq).2.1) (mem_filter.mp hq).2.2.2 (modStep q)
  let w := fun q => if x q = x (f q) then g (x q) else g (x (f q)) + 1
  have height (q : ℕ) (hq : q ∈ T) : 0 < w q ∧ w q ≤ g (x q) := by
    dsimp only [w]
    split_ifs with he
    · exact ⟨((edge q hq).1 he).1, le_rfl⟩
    · exact ⟨by omega, ((edge q hq).2 he).1⟩
  have acc := run_accounting T f (fun q => 10 - w q) P inj
    (fun q hq => by have := (height q hq).1; omega) (by
      intro q hq hr
      have hmax := (height q hq).2.trans (hg _)
      have hnext := height (f q) hr
      have hmax' := hnext.2.trans (hg _)
      by_cases eq1 : x q = x (f q)
      · have hw : w q = g (x (f q)) := by simp [w,eq1]
        by_cases eq2 : x (f q) = x (f (f q))
        · have hv : 0 < (v (f q)).val := Nat.pos_of_ne_zero fun h =>
            (mem_filter.mp hr).2.2.1 (Nat.dvd_iff_mod_eq_zero.mpr h)
          have he := ((edge q hq).1 eq1).2 (v (f q)) hv (by
            simpa only [eq1, ← eq2] using modStep (f q))
          have hm : q ∈ P := mem_filter.mpr
            ⟨hq,hr,congrArg Fin.val eq1,congrArg Fin.val eq2,congrArg Fin.val he⟩
          rw [if_pos hm]
          omega
        · have hs := ((edge (f q) hr).2 eq2).2 (by
            refine ⟨v q, Nat.pos_of_ne_zero (fun h => (mem_filter.mp hq).2.2.1
              (Nat.dvd_iff_mod_eq_zero.mpr h)), ?_⟩
            simpa only [eq1] using modStep q)
          have hw' : w (f q) = g (x (f (f q))) + 1 := if_neg eq2
          split_ifs <;> omega
      · have hw : w q = g (x (f q)) + 1 := if_neg eq1
        split_ifs <;> omega)
  exact acc.trans (Nat.add_le_add (Nat.mul_le_mul_left _ exits) stays)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R2_H2_R1
