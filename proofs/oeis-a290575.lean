import OMAStatements.S_oeis_a290575
import Mathlib

namespace OEISA290575Proof

open OMA.S_oeis_a290575
open scoped BigOperators

section Conjunct1

private lemma centralBinom_even (k : ℕ) (hk : 1 ≤ k) :
    (2 * k).choose k = 2 * (2 * (k - 1) + 1).choose (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel, show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
    Nat.choose_succ_succ, Nat.choose_symm_half, ← two_mul]

private lemma a_term_eq (n k : ℕ) (hk : k ≤ n) :
    n.choose k * (2 * k).choose n = (2 * k).choose k * k.choose (n - k) := by
  rw [Nat.mul_comm (n.choose k), Nat.choose_mul hk, show 2 * k - k = k by omega]

private def halfB (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1),
    if k = 0 then 0 else ((2 * (k - 1) + 1).choose (k - 1) * k.choose (n - k)) ^ 2

private lemma a_zero : a 0 = 1 := by decide

private lemma a_succ_eq_four_mul (n : ℕ) : a (n + 1) = 4 * halfB (n + 1) := by
  simp only [a, halfB, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rcases k with _ | k
  · simp
  · rw [if_neg (Nat.succ_ne_zero k), a_term_eq (n + 1) (k + 1) hkn,
      centralBinom_even (k + 1) (Nat.succ_pos k)]
    simp only [Nat.add_sub_cancel]
    ring

private def hSeq : ℕ → ℤ
  | 0 => 0
  | n + 1 => (halfB (n + 1) : ℤ) - ∑ i : Fin n, hSeq (i.1 + 1) * hSeq (n - i.1)
decreasing_by all_goals omega

private lemma hSeq_zero : hSeq 0 = 0 := by rw [hSeq]

private lemma hSeq_succ (n : ℕ) :
    hSeq (n + 1) + ∑ i : Fin n, hSeq (i.1 + 1) * hSeq (n - i.1) = (halfB (n + 1) : ℤ) := by
  rw [hSeq]
  ring

private lemma conjunct1 :
    ∃ G : PowerSeries ℤ, G ^ 2 = PowerSeries.mk fun n => (a n : ℤ) := by
  let H : PowerSeries ℤ := PowerSeries.mk hSeq
  refine ⟨1 + 2 * H, ?_⟩
  ext k
  have h4 : PowerSeries.C (4 : ℤ) = 4 := by norm_num
  have hsq : (1 + 2 * H) ^ 2 = 1 + PowerSeries.C 4 * (H + H * H) := by
    rw [h4]
    ring
  rw [hsq, map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul]
  cases k with
  | zero =>
    have h0 : PowerSeries.coeff 0 (H + H * H) = 0 := by
      rw [map_add, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
      simp [H, hSeq_zero]
    simp [h0, a_zero]
  | succ n =>
    have hconv : PowerSeries.coeff (n + 1) (H * H) =
        ∑ i : Fin n, hSeq (i.1 + 1) * hSeq (n - i.1) := by
      dsimp only [H]
      rw [PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => PowerSeries.coeff i (PowerSeries.mk hSeq) *
            PowerSeries.coeff j (PowerSeries.mk hSeq)),
        Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [PowerSeries.coeff_mk, Nat.sub_self, hSeq_zero, mul_zero, zero_mul, add_zero,
        Nat.sub_zero]
      rw [Fin.sum_univ_eq_sum_range (fun k => hSeq (k + 1) * hSeq (n - k)) n]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [show n + 1 - (i + 1) = n - i by omega]
    have hstep : PowerSeries.coeff (n + 1) (H + H * H) = (halfB (n + 1) : ℤ) := by
      rw [map_add, PowerSeries.coeff_mk, hconv, hSeq_succ]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_add, hstep,
      PowerSeries.coeff_mk, a_succ_eq_four_mul n]
    push_cast
    ring

end Conjunct1

section MacMahon

private def Amat : Matrix (Fin 4) (Fin 4) ℚ :=
  !![ 1,  1,  1,  1;
      1,  1,  1, -1;
      1,  1, -1, -1;
      1, -1, -1,  1]

private noncomputable def denPoly : MvPolynomial (Fin 4) ℚ :=
  let x := MvPolynomial.X (0 : Fin 4)
  let y := MvPolynomial.X (1 : Fin 4)
  let z := MvPolynomial.X (2 : Fin 4)
  let t := MvPolynomial.X (3 : Fin 4)
  1 - x - y + z - t - 2 * (x * z + y * z + z * t) + 4 * (x * y * t + x * z * t) +
    8 * x * y * z * t

private lemma coe_denPoly : MvPolynomial.coeToMvPowerSeries.ringHom denPoly = den := by
  have hX : ∀ i : Fin 4, MvPolynomial.coeToMvPowerSeries.ringHom (MvPolynomial.X i : MvPolynomial (Fin 4) ℚ) =
      MvPowerSeries.X i := fun i => by ext α; simp
  simp only [denPoly, den, map_add, map_sub, map_mul, map_one, map_ofNat, hX]

private noncomputable def Mmat : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) ℚ) :=
  fun i j => (if i = j then 1 else 0) - MvPolynomial.C (Amat i j) * MvPolynomial.X i

private lemma det_Mmat_eq : Mmat.det = denPoly := by
  have h10 : Fin.succAbove (1 : Fin 4) 0 = 0 := by decide
  have h11 : Fin.succAbove (1 : Fin 4) 1 = 2 := by decide
  have h12 : Fin.succAbove (1 : Fin 4) 2 = 3 := by decide
  have h20 : Fin.succAbove (2 : Fin 4) 0 = 0 := by decide
  have h21 : Fin.succAbove (2 : Fin 4) 1 = 1 := by decide
  have h22 : Fin.succAbove (2 : Fin 4) 2 = 3 := by decide
  have h30 : Fin.succAbove (3 : Fin 4) 0 = 0 := by decide
  have h31 : Fin.succAbove (3 : Fin 4) 1 = 1 := by decide
  have h32 : Fin.succAbove (3 : Fin 4) 2 = 2 := by decide
  rw [Matrix.det_succ_column_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply,
    Fin.succAbove_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    h10, h11, h12, h20, h21, h22, h30, h31, h32]
  simp [Mmat, Amat, denPoly]
  ring

private noncomputable def Lform (i : Fin 4) : MvPolynomial (Fin 4) ℚ :=
  ∑ j : Fin 4, MvPolynomial.C (Amat i j) * MvPolynomial.X j

private noncomputable def macSeries : MvPowerSeries (Fin 4) ℚ :=
  fun α => MvPolynomial.coeff α (∏ i : Fin 4, Lform i ^ (α i))

private lemma macSeries_coeff (α : Fin 4 →₀ ℕ) :
    MvPowerSeries.coeff α macSeries = MvPolynomial.coeff α (∏ i : Fin 4, Lform i ^ (α i)) := rfl

private lemma find_cycle (T : Finset (Fin 4)) (hT : T.Nonempty) (f : Fin 4 → Fin 4)
    (hf : ∀ i ∈ T, f i ∈ T) :
    ∃ l : List (Fin 4), l.Nodup ∧ 0 < l.length ∧ (∀ x ∈ l, x ∈ T) ∧
      (∀ x ∈ l, f x ∈ l) ∧ (∀ x ∈ l, l.formPerm x = f x) := by
  classical
  obtain ⟨a0, ha0⟩ := hT
  have hmem : ∀ k : ℕ, f^[k] a0 ∈ T := by
    intro k
    induction k with
    | zero => simpa
    | succ k ih => simpa [Function.iterate_succ_apply'] using hf _ ih
  have hex : ∃ j : ℕ, ∃ i < j, f^[i] a0 = f^[j] a0 := by
    by_contra hno
    push Not at hno
    have hinj : Set.InjOn (fun k : Fin (T.card + 1) => f^[k.1] a0)
        ↑(Finset.univ : Finset (Fin (T.card + 1))) := by
      intro x _ y _ hxy
      rcases lt_trichotomy x.1 y.1 with h | h | h
      · exact absurd hxy (hno y.1 x.1 h)
      · exact Fin.ext h
      · exact absurd hxy.symm (hno x.1 y.1 h)
    have hsub : Finset.image (fun k : Fin (T.card + 1) => f^[k.1] a0) Finset.univ ⊆ T := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
      exact hmem k.1
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  let j := Nat.find hex
  have hj_spec : ∃ i < j, f^[i] a0 = f^[j] a0 := Nat.find_spec hex
  obtain ⟨i, hij, heq⟩ := hj_spec
  let m := j - i
  have hm_pos : 0 < m := Nat.sub_pos_of_lt hij
  let c := f^[i] a0
  let l : List (Fin 4) := List.ofFn fun u : Fin m => f^[u.1] c
  have hl_len : l.length = m := by simp [l]
  have hl_nodup : l.Nodup := by
    rw [List.nodup_ofFn]
    intro u v huv
    rcases lt_trichotomy u.1 v.1 with h | h | h
    · have hlt : i + v.1 < j := by omega
      have heq' : f^[i + u.1] a0 = f^[i + v.1] a0 := by
        rw [Nat.add_comm i u.1, Nat.add_comm i v.1, Function.iterate_add_apply,
          Function.iterate_add_apply]
        exact huv
      exact absurd (Nat.find_min hex hlt ⟨i + u.1, by omega, heq'⟩) False.elim
    · exact Fin.ext h
    · have hlt : i + u.1 < j := by omega
      have heq' : f^[i + v.1] a0 = f^[i + u.1] a0 := by
        rw [Nat.add_comm i v.1, Nat.add_comm i u.1, Function.iterate_add_apply,
          Function.iterate_add_apply]
        exact huv.symm
      exact absurd (Nat.find_min hex hlt ⟨i + v.1, by omega, heq'⟩) False.elim
  have hm_cyc : f^[m] c = c := by
    simpa [c, ← Function.iterate_add_apply, show m + i = j by omega] using heq.symm
  refine ⟨l, hl_nodup, by simpa [hl_len] using hm_pos, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨u, _, rfl⟩ := List.getElem_of_mem hx
    simp only [l, List.getElem_ofFn, c, ← Function.iterate_add_apply]
    exact hmem _
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hx
    have hu' : u < m := by simpa [hl_len] using hu
    simp only [l, List.getElem_ofFn, ← Function.iterate_succ_apply', Nat.succ_eq_add_one]
    by_cases hlast : u + 1 < m
    · exact List.mem_ofFn.mpr ⟨⟨u + 1, hlast⟩, rfl⟩
    · have hum : u + 1 = m := by omega
      rw [hum, hm_cyc]
      exact List.mem_ofFn.mpr ⟨⟨0, hm_pos⟩, rfl⟩
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem hx
    have hu' : u < m := by simpa [hl_len] using hu
    have hidx : (u + 1) % l.length = (u + 1) % m := by rw [hl_len]
    rw [List.formPerm_apply_getElem l hl_nodup u hu]
    simp only [l, List.getElem_ofFn, ← Function.iterate_succ_apply', Nat.succ_eq_add_one, hidx]
    by_cases hlast : u + 1 < m
    · rw [Nat.mod_eq_of_lt hlast]
    · have hum : u + 1 = m := by omega
      rw [hum, Nat.mod_self, Function.iterate_zero_apply, hm_cyc]

private lemma perm_mem_of_out_fix {S : Finset (Fin 4)} {π : Equiv.Perm (Fin 4)}
    (hπ_out : ∀ i ∉ S, π i = i) {i : Fin 4} (hi : i ∈ S) : π i ∈ S := by
  by_contra hnot
  have hfix : π (π i) = π i := hπ_out _ hnot
  have hpi : π i = i := π.injective hfix
  exact hnot (by rw [hpi]; exact hi)

private lemma inner_sum_eq_zero (T : Finset (Fin 4)) (hT : T.Nonempty) (f : Fin 4 → Fin 4)
    (hf : ∀ i ∈ T, f i ∈ T) :
    ∑ S ∈ T.powerset,
      ∑ π : Equiv.Perm (Fin 4) with (∀ i ∉ S, π i = i) ∧ (∀ i ∈ S, π i = f i),
        ((Equiv.Perm.sign π : ℤ) : ℚ) * (-1 : ℚ) ^ S.card = 0 := by
  classical
  obtain ⟨l, hl_nodup, hl_pos, hl_sub, hl_closed, hl_perm⟩ := find_cycle T hT f hf
  let C : Finset (Fin 4) := l.toFinset
  let cyc : Equiv.Perm (Fin 4) := l.formPerm
  have hC_ne : C.Nonempty := ⟨l[0]'hl_pos, List.mem_toFinset.mpr (List.getElem_mem hl_pos)⟩
  have hC_sub : C ⊆ T := fun x hx => hl_sub x (List.mem_toFinset.mp hx)
  have hcyc_in : ∀ x ∈ C, cyc x = f x := fun x hx => hl_perm x (List.mem_toFinset.mp hx)
  have hcyc_out : ∀ x ∉ C, cyc x = x := fun x hx =>
    List.formPerm_apply_of_notMem (fun h => hx (List.mem_toFinset.mpr h))
  have hcyc_mem : ∀ x ∈ C, f x ∈ C := fun x hx =>
    List.mem_toFinset.mpr (hl_closed x (List.mem_toFinset.mp hx))
  have hcyc_sign : ((Equiv.Perm.sign cyc : ℤ) : ℚ) = - (-1 : ℚ) ^ C.card := by
    rcases Nat.eq_or_lt_of_le hl_pos with h1 | h2
    · obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp h1.symm
      have hC_eq : C = {a} := by simp [C, ha]
      have hcyc_eq : cyc = 1 := by simp [cyc, ha]
      rw [hcyc_eq, hC_eq, Equiv.Perm.sign_one]
      norm_num
    · have hc : cyc.IsCycle := List.isCycle_formPerm hl_nodup h2
      have hne1 : ∀ x : Fin 4, l ≠ [x] := by
        intro x hx
        simp [hx] at h2
      have hsupp : cyc.support = C := List.support_formPerm_of_nodup l hl_nodup hne1
      have hsign := Equiv.Perm.IsCycle.sign hc
      rw [hsupp] at hsign
      rw [hsign]
      simp
  let valid : Finset (Finset (Fin 4) × Equiv.Perm (Fin 4)) :=
    (T.powerset ×ˢ Finset.univ).filter fun p =>
      (∀ i ∉ p.1, p.2 i = i) ∧ (∀ i ∈ p.1, p.2 i = f i)
  have hsum_valid :
      (∑ S ∈ T.powerset,
        ∑ π : Equiv.Perm (Fin 4) with (∀ i ∉ S, π i = i) ∧ (∀ i ∈ S, π i = f i),
          ((Equiv.Perm.sign π : ℤ) : ℚ) * (-1 : ℚ) ^ S.card) =
      ∑ p ∈ valid, ((Equiv.Perm.sign p.2 : ℤ) : ℚ) * (-1 : ℚ) ^ p.1.card := by
    rw [Finset.sum_sigma']
    simp only [valid]
    refine Finset.sum_bij (fun ⟨S, π⟩ _ => (S, π)) ?_ ?_ ?_ ?_
    · intro ⟨S, π⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1, Finset.mem_univ _⟩, hp.2.2⟩
    · intro ⟨S1, π1⟩ _ ⟨S2, π2⟩ _ h
      simpa using h
    · intro ⟨S, π⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp
      exact ⟨⟨S, π⟩, Finset.mem_sigma.mpr ⟨hp.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2⟩⟩, rfl⟩
    · intro _ _; rfl
  rw [hsum_valid]
  have hdisj_or_sub : ∀ (S : Finset (Fin 4)) (π : Equiv.Perm (Fin 4)),
      (∀ i ∉ S, π i = i) → (∀ i ∈ S, π i = f i) →
      C ⊆ S ∨ Disjoint C S := by
    intro S π hπ_out hπ_in
    by_cases hd : Disjoint C S
    · exact Or.inr hd
    · left
      rw [Finset.not_disjoint_iff] at hd
      obtain ⟨x0, hx0C, hx0S⟩ := hd
      have horbit : ∀ k : ℕ, cyc^[k] x0 ∈ S := by
        intro k
        induction k with
        | zero => simpa
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          have hyC : cyc^[k] x0 ∈ C := by
            clear ih hx0S
            induction k with
            | zero => simpa
            | succ k ihC =>
              rw [Function.iterate_succ_apply', hcyc_in _ ihC]
              exact hcyc_mem _ ihC
          rw [hcyc_in _ hyC, ← hπ_in _ ih]
          exact perm_mem_of_out_fix hπ_out ih
      intro y hyC
      have hl_x0 : x0 ∈ l := List.mem_toFinset.mp hx0C
      have hl_y : y ∈ l := List.mem_toFinset.mp hyC
      rcases Nat.eq_or_lt_of_le hl_pos with h1 | h2
      · obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp h1.symm
        have hx0a : x0 = a := by simpa [ha] using hl_x0
        have hya : y = a := by simpa [ha] using hl_y
        rwa [hya, ← hx0a]
      · have hc : cyc.IsCycle := List.isCycle_formPerm hl_nodup h2
        have hne1 : ∀ x : Fin 4, l ≠ [x] := by
          intro x hx
          simp [hx] at h2
        have hsupp : cyc.support = C := List.support_formPerm_of_nodup l hl_nodup hne1
        have hs : cyc.SameCycle x0 y :=
          hc.sameCycle (Equiv.Perm.mem_support.mp (hsupp.symm ▸ hx0C))
            (Equiv.Perm.mem_support.mp (hsupp.symm ▸ hyC))
        obtain ⟨k, _, hk⟩ := hs.exists_pow_eq'
        rw [← hk]
        simpa [Equiv.Perm.coe_pow] using horbit k
  let g : Finset (Fin 4) × Equiv.Perm (Fin 4) → Finset (Fin 4) × Equiv.Perm (Fin 4) :=
    fun p => if C ⊆ p.1 then (p.1 \ C, cyc⁻¹ * p.2) else (p.1 ∪ C, cyc * p.2)
  refine Finset.sum_involution (fun p _ => g p) ?_ ?_ ?_ ?_
  · intro ⟨S, π⟩ hp
    simp only [valid, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hp
    rcases hp with ⟨hST, hπ_out, hπ_in⟩
    dsimp only [g]
    split_ifs with hCS
    · have h1 : (cyc⁻¹ * π).sign = cyc.sign * π.sign := by
        rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_inv]
      have hcard : S.card = (S \ C).card + C.card := by
        have := Finset.card_sdiff_add_card_inter S C
        rw [Finset.inter_eq_right.mpr hCS] at this
        exact this.symm
      rw [h1, Units.val_mul, Int.cast_mul, hcyc_sign, hcard, pow_add]
      ring
    · have hdisj := (hdisj_or_sub S π hπ_out hπ_in).resolve_left hCS
      have hsq : (-1 : ℚ) ^ C.card * (-1 : ℚ) ^ C.card = 1 := by
        rw [← mul_pow]
        norm_num
      rw [Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul, hcyc_sign,
        Finset.card_union_of_disjoint hdisj.symm, pow_add]
      calc
        ((Equiv.Perm.sign π : ℤ) : ℚ) * (-1 : ℚ) ^ S.card +
            -(-1 : ℚ) ^ C.card * ((Equiv.Perm.sign π : ℤ) : ℚ) *
              ((-1 : ℚ) ^ S.card * (-1 : ℚ) ^ C.card)
          = ((Equiv.Perm.sign π : ℤ) : ℚ) * (-1 : ℚ) ^ S.card -
              ((Equiv.Perm.sign π : ℤ) : ℚ) * (-1 : ℚ) ^ S.card *
                ((-1 : ℚ) ^ C.card * (-1 : ℚ) ^ C.card) := by ring
        _ = 0 := by rw [hsq]; ring
  · intro ⟨S, π⟩ _ _
    dsimp only [g]
    split_ifs with hCS
    · intro h
      have h1 : S \ C = S := (Prod.mk.inj h).1
      obtain ⟨c, hc⟩ := hC_ne
      have : c ∈ S \ C := h1.symm ▸ hCS hc
      exact (Finset.mem_sdiff.mp this).2 hc
    · intro h
      have h1 : S ∪ C = S := (Prod.mk.inj h).1
      exact hCS (Finset.union_eq_left.mp h1)
  · intro ⟨S, π⟩ hp
    simp only [valid, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hp ⊢
    rcases hp with ⟨hST, hπ_out, hπ_in⟩
    have hST' : S ⊆ T := Finset.mem_powerset.mp hST
    dsimp only [g]
    split_ifs with hCS
    · refine ⟨Finset.mem_powerset.mpr (Finset.sdiff_subset.trans hST'), ?_, ?_⟩
      · intro i hi
        rw [Equiv.Perm.mul_apply]
        by_cases hiS : i ∈ S
        · have hiC : i ∈ C := by
            by_contra hnot
            exact hi (Finset.mem_sdiff.mpr ⟨hiS, hnot⟩)
          rw [hπ_in i hiS, ← hcyc_in i hiC, ← Equiv.Perm.mul_apply, inv_mul_cancel,
            Equiv.Perm.one_apply]
        · have hiC : i ∉ C := fun h => hiS (hCS h)
          rw [hπ_out i hiS]
          exact (Equiv.Perm.eq_inv_iff_eq.mpr (hcyc_out i hiC)).symm
      · intro i hi
        obtain ⟨hiS, hiC⟩ := Finset.mem_sdiff.mp hi
        rw [Equiv.Perm.mul_apply, hπ_in i hiS]
        have hfiC : f i ∉ C := by
          intro hfi
          have hcC : cyc⁻¹ (f i) ∈ C := by
            by_contra hnot
            have hfix : cyc (cyc⁻¹ (f i)) = cyc⁻¹ (f i) := hcyc_out _ hnot
            rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at hfix
            exact hnot (hfix ▸ hfi)
          have hcS : cyc⁻¹ (f i) ∈ S := hCS hcC
          have hpeq : π (cyc⁻¹ (f i)) = π i := by
            rw [hπ_in _ hcS, hπ_in i hiS, ← hcyc_in _ hcC, ← Equiv.Perm.mul_apply,
              mul_inv_cancel, Equiv.Perm.one_apply]
          exact hiC (π.injective hpeq ▸ hcC)
        exact (Equiv.Perm.eq_inv_iff_eq.mpr (hcyc_out (f i) hfiC)).symm
    · have hdisj := (hdisj_or_sub S π hπ_out hπ_in).resolve_left hCS
      refine ⟨Finset.mem_powerset.mpr (Finset.union_subset hST' hC_sub), ?_, ?_⟩
      · intro i hi
        simp only [Finset.mem_union, not_or] at hi
        rw [Equiv.Perm.mul_apply, hπ_out i hi.1, hcyc_out i hi.2]
      · intro i hi
        rw [Equiv.Perm.mul_apply]
        rcases Finset.mem_union.mp hi with hiS | hiC
        · rw [hπ_in i hiS]
          have hfiC : f i ∉ C := by
            intro hfi
            have hpiS : π i ∈ S := perm_mem_of_out_fix hπ_out hiS
            rw [hπ_in i hiS] at hpiS
            exact Finset.disjoint_left.mp hdisj hfi hpiS
          exact hcyc_out (f i) hfiC
        · have hiS : i ∉ S := Finset.disjoint_left.mp hdisj hiC
          rw [hπ_out i hiS, hcyc_in i hiC]
  · intro ⟨S, π⟩ hp
    simp only [valid, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hp
    have hdisj_or := hdisj_or_sub S π hp.2.1 hp.2.2
    dsimp only [g]
    by_cases hCS : C ⊆ S
    · have hnot : ¬ C ⊆ S \ C := by
        intro h2
        obtain ⟨c, hc⟩ := hC_ne
        exact (Finset.mem_sdiff.mp (h2 hc)).2 hc
      rw [if_pos hCS]
      dsimp only
      rw [if_neg hnot]
      refine Prod.ext (Finset.sdiff_union_of_subset hCS) (by simp [← mul_assoc])
    · have hsubU : C ⊆ S ∪ C := Finset.subset_union_right
      have hdisj := hdisj_or.resolve_left hCS
      have h3 : cyc⁻¹ * (cyc * π) = π := by simp [← mul_assoc]
      rw [if_neg hCS]
      dsimp only
      rw [if_pos hsubU]
      exact Prod.ext (Finset.union_sdiff_cancel_right hdisj.symm) h3

private noncomputable def ind4 (S : Finset (Fin 4)) : Fin 4 →₀ ℕ :=
  ∑ i ∈ S, Finsupp.single i 1

private lemma ind4_apply (S : Finset (Fin 4)) (i : Fin 4) :
    ind4 S i = if i ∈ S then 1 else 0 := by
  simp only [ind4, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
  rw [Finset.sum_ite_eq']

private lemma ind4_le_iff (S : Finset (Fin 4)) (α : Fin 4 →₀ ℕ) :
    ind4 S ≤ α ↔ S ⊆ α.support := by
  constructor
  · intro h i hi
    have := h i
    rw [ind4_apply, if_pos hi] at this
    exact Finsupp.mem_support_iff.mpr (by omega)
  · intro h i
    rw [ind4_apply]
    split_ifs with hi
    · exact Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (h hi)))
    · exact Nat.zero_le _

private lemma Mmat_det_expand :
    Mmat.det = ∑ S : Finset (Fin 4),
      ∑ π : Equiv.Perm (Fin 4) with (∀ i ∉ S, π i = i),
        (((Equiv.Perm.sign π : ℤ) : ℚ) * (-1 : ℚ) ^ S.card * (∏ i ∈ S, Amat i (π i))) •
          MvPolynomial.monomial (ind4 S) (1 : ℚ) := by
  classical
  rw [← Matrix.det_transpose, Matrix.det_apply']
  have hprod : ∀ π : Equiv.Perm (Fin 4),
      (∏ i : Fin 4, Mmat.transpose (π i) i) =
        ∑ S : Finset (Fin 4),
          (if ∀ i ∉ S, π i = i then
            MvPolynomial.C ((-1 : ℚ) ^ S.card * ∏ i ∈ S, Amat i (π i)) *
              MvPolynomial.monomial (ind4 S) 1
          else 0) := by
    intro π
    have hm : ∀ i : Fin 4, Mmat.transpose (π i) i =
        (if i = π i then (1 : MvPolynomial (Fin 4) ℚ) else 0) +
          (- MvPolynomial.C (Amat i (π i)) * MvPolynomial.X i) := by
      intro i; simp [Mmat, sub_eq_add_neg]
    simp_rw [hm]
    rw [Finset.prod_add]
    refine Finset.sum_bij (fun T _ => Finset.univ \ T)
      (fun _ _ => Finset.mem_univ _)
      (fun T1 h1 T2 h2 heq => by
        have ht1 : T1 ⊆ Finset.univ := Finset.mem_powerset.mp h1
        have ht2 : T2 ⊆ Finset.univ := Finset.mem_powerset.mp h2
        rw [← Finset.sdiff_sdiff_eq_self ht1, ← Finset.sdiff_sdiff_eq_self ht2, heq])
      (fun S _ => ⟨Finset.univ \ S, Finset.mem_powerset.mpr (Finset.sdiff_subset),
        Finset.sdiff_sdiff_eq_self (Finset.subset_univ S)⟩)
      fun T _ => ?_
    have hind : (∏ i ∈ T, if i = π i then (1 : MvPolynomial (Fin 4) ℚ) else 0) =
        if ∀ i ∉ Finset.univ \ T, π i = i then 1 else 0 := by
      by_cases h : ∀ i ∉ Finset.univ \ T, π i = i
      · rw [if_pos h]
        refine Finset.prod_eq_one fun i hi => ?_
        have hi' : i ∉ Finset.univ \ T := fun hc => (Finset.mem_sdiff.mp hc).2 hi
        rw [if_pos (h i hi').symm]
      · rw [if_neg h]
        push Not at h
        obtain ⟨i, hiS, hne⟩ := h
        have hiT : i ∈ T := by
          by_contra hnot
          exact hiS (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hnot⟩)
        exact Finset.prod_eq_zero hiT (if_neg (Ne.symm hne))
    have hmon : (∏ i ∈ Finset.univ \ T, (- MvPolynomial.C (Amat i (π i)) * MvPolynomial.X i)) =
        MvPolynomial.C ((-1 : ℚ) ^ (Finset.univ \ T).card * ∏ i ∈ Finset.univ \ T, Amat i (π i)) *
          MvPolynomial.monomial (ind4 (Finset.univ \ T)) 1 := by
      have h1 : ∀ i ∈ Finset.univ \ T, (- MvPolynomial.C (Amat i (π i)) * MvPolynomial.X i) =
          MvPolynomial.C ((-1 : ℚ) * Amat i (π i)) * MvPolynomial.X i := fun i _ => by
        simp [map_neg]
      have hpm : (∏ i ∈ Finset.univ \ T, (MvPolynomial.X i : MvPolynomial (Fin 4) ℚ)) =
          MvPolynomial.monomial (ind4 (Finset.univ \ T)) 1 := by
        dsimp only [ind4]
        induction (Finset.univ \ T) using Finset.induction_on with
        | empty => simp
        | @insert a s has ih =>
          rw [Finset.prod_insert has, Finset.sum_insert has, ih, MvPolynomial.X,
            MvPolynomial.monomial_mul, mul_one]
      rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, ← map_prod, Finset.prod_mul_distrib,
        Finset.prod_const, hpm]
    rw [hind, hmon]
    split_ifs <;> simp
  simp_rw [hprod, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun π _ => ?_
  split_ifs with h
  · have hcast : ((π.sign : ℤ) : MvPolynomial (Fin 4) ℚ) = MvPolynomial.C ((π.sign : ℤ) : ℚ) := by
      simp
    rw [hcast, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.C_mul_monomial,
      MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    congr 1
    ring
  · simp

private lemma den_mul_macSeries_coeff (α : Fin 4 →₀ ℕ) :
    MvPowerSeries.coeff α (den * macSeries) =
      ∑ S ∈ α.support.powerset,
        ∑ π : Equiv.Perm (Fin 4) with (∀ i ∉ S, π i = i),
          ((Equiv.Perm.sign π : ℤ) : ℚ) * (-1 : ℚ) ^ S.card * (∏ i ∈ S, Amat i (π i)) *
            MvPowerSeries.coeff (α - ind4 S) macSeries := by
  classical
  have hcoeff : ∀ (p : MvPolynomial (Fin 4) ℚ) (β : Fin 4 →₀ ℕ),
      MvPowerSeries.coeff β (MvPolynomial.coeToMvPowerSeries.ringHom p) =
        MvPolynomial.coeff β p := fun _ _ => by simp
  rw [← coe_denPoly, ← det_Mmat_eq, MvPowerSeries.coeff_mul]
  simp_rw [hcoeff, Mmat_det_expand]
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul,
    MvPolynomial.coeff_monomial]
  have hswap1 : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal α,
      (∑ S : Finset (Fin 4),
        ∑ π : Equiv.Perm (Fin 4) with (∀ i ∉ S, π i = i),
          ((Equiv.Perm.sign π : ℤ) : ℚ) * (-1 : ℚ) ^ S.card * (∏ i ∈ S, Amat i (π i)) *
            if ind4 S = p.1 then 1 else 0) * MvPowerSeries.coeff p.2 macSeries =
      ∑ S : Finset (Fin 4),
        if p.1 = ind4 S then
          (∑ π : Equiv.Perm (Fin 4) with (∀ i ∉ S, π i = i),
            ((Equiv.Perm.sign π : ℤ) : ℚ) * (-1 : ℚ) ^ S.card * (∏ i ∈ S, Amat i (π i)) *
              MvPowerSeries.coeff p.2 macSeries)
        else 0 := by
    intro p _
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.sum_mul]
    by_cases h : p.1 = ind4 S
    · rw [if_pos h]
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [if_pos h.symm, mul_one]
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun π _ => ?_
      rw [if_neg (fun heq => h heq.symm), mul_zero, zero_mul]
  rw [Finset.sum_congr rfl hswap1, Finset.sum_comm]
  have hcoll : ∀ S : Finset (Fin 4),
      (∑ p ∈ Finset.HasAntidiagonal.antidiagonal α,
        if p.1 = ind4 S then
          ∑ π : Equiv.Perm (Fin 4) with (∀ i ∉ S, π i = i),
            ((Equiv.Perm.sign π : ℤ) : ℚ) * (-1 : ℚ) ^ S.card * (∏ i ∈ S, Amat i (π i)) *
              MvPowerSeries.coeff p.2 macSeries
        else 0) =
      if S ∈ α.support.powerset then
        ∑ π : Equiv.Perm (Fin 4) with (∀ i ∉ S, π i = i),
          ((Equiv.Perm.sign π : ℤ) : ℚ) * (-1 : ℚ) ^ S.card * (∏ i ∈ S, Amat i (π i)) *
            MvPowerSeries.coeff (α - ind4 S) macSeries
      else 0 := by
    intro S
    by_cases hS : S ∈ α.support.powerset
    · rw [if_pos hS]
      have hle : ind4 S ≤ α := (ind4_le_iff S α).mpr (Finset.mem_powerset.mp hS)
      have hmem : (ind4 S, α - ind4 S) ∈ Finset.HasAntidiagonal.antidiagonal α := by
        rw [Finset.HasAntidiagonal.mem_antidiagonal, add_tsub_cancel_of_le hle]
      rw [Finset.sum_eq_single (ind4 S, α - ind4 S)]
      · simp
      · intro p hp hne
        rw [if_neg]
        intro heq
        apply hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        ext1
        · exact heq
        · dsimp; rw [← hp, heq, add_tsub_cancel_left]
      · intro hnot; exact absurd hmem hnot
    · rw [if_neg hS]
      have hnle : ¬ (ind4 S ≤ α) := fun h => hS (Finset.mem_powerset.mpr ((ind4_le_iff S α).mp h))
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [if_neg]
      intro heq
      apply hnle
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      rw [← hp, heq]
      exact le_self_add
  rw [Finset.sum_congr rfl (fun S _ => hcoll S), ← Finset.sum_filter]
  refine Finset.sum_congr (by ext S; simp) fun _ _ => rfl

private lemma den_mul_macSeries_eq_one : den * macSeries = 1 := by
  classical
  ext α
  rw [MvPowerSeries.coeff_one, den_mul_macSeries_coeff]
  by_cases hα : α = 0
  · subst hα
    simp only [Finsupp.support_zero, Finset.powerset_empty, Finset.sum_singleton,
      Finset.card_empty, pow_zero, mul_one, Finset.prod_empty, ↓reduceIte]
    have hperm : (Finset.univ.filter fun π : Equiv.Perm (Fin 4) => ∀ i ∉ (∅ : Finset (Fin 4)), π i = i) = {1} := by
      ext π
      simp [Equiv.Perm.ext_iff]
    rw [hperm, Finset.sum_singleton, Equiv.Perm.sign_one]
    simp [macSeries_coeff]
  · rw [if_neg hα]
    have hT : α.support.Nonempty := Finsupp.support_nonempty_iff.mpr hα
    let AllSlots := Σ i : Fin 4, Fin (α i)
    let slot0 (i : Fin 4) (hi : i ∈ α.support) : AllSlots :=
      ⟨i, ⟨0, Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)⟩⟩
    let Dom (S : Finset (Fin 4)) (i : Fin 4) : Finset (Fin (α i)) :=
      if hi : i ∈ S then
        if hiα : i ∈ α.support then
          Finset.univ.erase ⟨0, Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hiα)⟩
        else Finset.univ
      else Finset.univ
    let Slots (S : Finset (Fin 4)) : Finset AllSlots := Finset.univ.sigma (Dom S)
    have hmac_expand : ∀ S ∈ α.support.powerset,
        macSeries.coeff (α - ind4 S) =
          ∑ w : { p : AllSlots // p ∈ Slots S } → Fin 4,
            if (∑ p, Finsupp.single (w p) 1 = α - ind4 S) then
              ∏ p, Amat p.1.1 (w p)
            else 0 := by
      intro S hS
      have hSsub : S ⊆ α.support := Finset.mem_powerset.mp hS
      rw [macSeries_coeff]
      have hpow : (∏ i : Fin 4, Lform i ^ ((α - ind4 S) i)) =
          ∏ p ∈ Slots S, Lform p.1 := by
        dsimp only [Slots]
        symm
        rw [Finset.prod_sigma]
        refine Finset.prod_congr rfl fun i _ => ?_
        dsimp only
        rw [Finset.prod_const]
        congr 1
        symm
        dsimp only [Dom]
        rw [Finsupp.tsub_apply, ind4_apply]
        by_cases hi : i ∈ S
        · have hiα : i ∈ α.support := hSsub hi
          rw [dif_pos hi, dif_pos hiα, if_pos hi, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fin]
        · rw [dif_neg hi, if_neg hi, Finset.card_univ, Fintype.card_fin, Nat.sub_zero]
      rw [hpow, ← Finset.prod_coe_sort (Slots S)]
      have hLform : ∀ p : { p : AllSlots // p ∈ Slots S },
          Lform p.1.1 = ∑ j ∈ (Finset.univ : Finset (Fin 4)), MvPolynomial.C (Amat p.1.1 j) * MvPolynomial.X j :=
        fun _ => rfl
      simp_rw [hLform]
      rw [Finset.prod_univ_sum (fun _ => (Finset.univ : Finset (Fin 4)))]
      rw [Fintype.piFinset_univ, MvPolynomial.coeff_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      have hmon : (∏ p : { p : AllSlots // p ∈ Slots S }, MvPolynomial.C (Amat p.1.1 (w p)) * MvPolynomial.X (w p)) =
          MvPolynomial.monomial (∑ p, Finsupp.single (w p) 1) (∏ p, Amat p.1.1 (w p)) := by
        have hpm : ∀ s : Finset { p : AllSlots // p ∈ Slots S },
            (∏ p ∈ s, (MvPolynomial.X (w p) : MvPolynomial (Fin 4) ℚ)) =
              MvPolynomial.monomial (∑ p ∈ s, Finsupp.single (w p) 1) 1 := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert x s hxs ih =>
            rw [Finset.prod_insert hxs, Finset.sum_insert hxs, ih, MvPolynomial.X,
              MvPolynomial.monomial_mul, mul_one]
        rw [Finset.prod_mul_distrib, ← map_prod, hpm, MvPolynomial.C_mul_monomial, mul_one]
      rw [hmon, MvPolynomial.coeff_monomial]
    have hreidx : ∀ S ∈ α.support.powerset, ∀ π : Equiv.Perm (Fin 4), (∀ i ∉ S, π i = i) →
        (∏ i ∈ S, Amat i (π i)) * macSeries.coeff (α - ind4 S) =
          ∑ W : AllSlots → Fin 4,
            if (∀ i : Fin 4, ∀ (hi : i ∈ α.support), i ∈ S → W (slot0 i hi) = π i) then
              if (∑ p : AllSlots, Finsupp.single (W p) 1 = α) then
                ∏ p : AllSlots, Amat p.1 (W p)
              else 0
            else 0 := by
      intro S hS π hπ_out
      have hSsub : S ⊆ α.support := Finset.mem_powerset.mp hS
      rw [hmac_expand S hS, Finset.mul_sum]
      rw [← Finset.sum_filter (p := fun W : AllSlots → Fin 4 =>
        ∀ i : Fin 4, ∀ (hi : i ∈ α.support), i ∈ S → W (slot0 i hi) = π i)]
      let toW : ({ p : AllSlots // p ∈ Slots S } → Fin 4) → (AllSlots → Fin 4) :=
        fun w p => if hp : p ∈ Slots S then w ⟨p, hp⟩ else π p.1
      refine Finset.sum_bij (fun w _ => toW w) ?_ ?_ ?_ ?_
      · intro w _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro i hi hiS
        have hnot : slot0 i hi ∉ Slots S := by
          intro hmem
          have h1 : (⟨0, Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)⟩ : Fin (α i)) ∈ Dom S i :=
            (Finset.mem_sigma.mp hmem).2
          dsimp only [Dom] at h1
          rw [dif_pos hiS, dif_pos hi] at h1
          exact (Finset.mem_erase.mp h1).1 rfl
        simp [toW, hnot, slot0]
      · intro w1 _ w2 _ hw
        funext ⟨p, hp⟩
        have := congr_fun hw p
        simpa [toW, hp] using this
      · intro W hW
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hW
        refine ⟨fun p => W p.1, Finset.mem_univ _, ?_⟩
        funext p
        dsimp only [toW]
        split_ifs with hp
        · rfl
        · rcases p with ⟨i, r⟩
          have hiS : i ∈ S := by
            by_contra hnot
            exact hp (Finset.mem_sigma.mpr ⟨Finset.mem_univ _, by simp [Dom, hnot]⟩)
          have hiα : i ∈ α.support := hSsub hiS
          have hr0 : r.1 = 0 := by
            by_contra hrne
            apply hp
            refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, ?_⟩
            simp only [Dom, dif_pos hiS, dif_pos hiα, Finset.mem_erase, Finset.mem_univ, and_true]
            exact fun h => hrne (congr_arg Fin.val h)
          have hr_eq : (⟨i, r⟩ : AllSlots) = slot0 i hiα := by
            congr 1
            ext; exact hr0
          rw [hr_eq, hW i hiα hiS]
      · intro w _
        have hnotSlots : ∀ p : AllSlots, p ∉ Slots S → ∃ i ∈ S, ∃ hiα : i ∈ α.support, p = slot0 i hiα := by
          intro ⟨i, r⟩ hp
          have hiS : i ∈ S := by
            by_contra hnot
            exact hp (Finset.mem_sigma.mpr ⟨Finset.mem_univ _, by simp [Dom, hnot]⟩)
          have hiα : i ∈ α.support := hSsub hiS
          have hr0 : r.1 = 0 := by
            by_contra hrne
            apply hp
            refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, ?_⟩
            simp only [Dom, dif_pos hiS, dif_pos hiα, Finset.mem_erase, Finset.mem_univ, and_true]
            exact fun h => hrne (congr_arg Fin.val h)
          exact ⟨i, hiS, hiα, by congr 1; ext; exact hr0⟩
        have hslot0_not_mem : ∀ i (hiS : i ∈ S), slot0 i (hSsub hiS) ∉ Slots S := by
          intro i hiS hmem
          have h1 : (⟨0, Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (hSsub hiS))⟩ : Fin (α i)) ∈ Dom S i :=
            (Finset.mem_sigma.mp hmem).2
          dsimp only [Dom] at h1
          rw [dif_pos hiS, dif_pos (hSsub hiS)] at h1
          exact (Finset.mem_erase.mp h1).1 rfl
        have hinj_slot0 : Function.Injective (fun i : { x // x ∈ S } => slot0 i.1 (hSsub i.2)) :=
          fun _ _ h => Subtype.ext (congr_arg Sigma.fst h)
        let slotEmb : { x // x ∈ S } ↪ AllSlots := ⟨fun i => slot0 i.1 (hSsub i.2), hinj_slot0⟩
        have hcomp_card : (Finset.univ \ Slots S) = S.attach.map slotEmb := by
          ext ⟨i, r⟩
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_attach,
            Subtype.exists]
          constructor
          · intro hp
            obtain ⟨i', hi'S, hi'α, heq⟩ := hnotSlots ⟨i, r⟩ hp
            exact ⟨i', hi'S, heq.symm⟩
          · rintro ⟨i', hi'S, heq⟩
            intro hmem
            rw [← heq] at hmem
            exact hslot0_not_mem i' hi'S hmem
        have hsum_single_toW : (∑ p : AllSlots, Finsupp.single (toW w p) 1) =
            (∑ p : { p : AllSlots // p ∈ Slots S }, Finsupp.single (w p) 1) + ind4 S := by
          rw [← Finset.sum_sdiff (Finset.subset_univ (Slots S))]
          have hsdiff : (∑ p ∈ Finset.univ \ Slots S, Finsupp.single (toW w p) 1) = ind4 S := by
            rw [hcomp_card, Finset.sum_map]
            have hterm : ∀ i ∈ S.attach, Finsupp.single (toW w (slotEmb i)) 1 =
                Finsupp.single (π i.1) 1 := by
              intro i _
              change Finsupp.single (toW w (slot0 i.1 (hSsub i.2))) 1 = Finsupp.single (π i.1) 1
              dsimp only [toW]
              rw [dif_neg (hslot0_not_mem i.1 i.2)]
            trans (∑ i ∈ S.attach, Finsupp.single (π i.1) 1)
            · exact Finset.sum_congr rfl hterm
            · rw [Finset.sum_attach S (fun i => Finsupp.single (π i) 1), ind4]
              refine Finset.sum_bij (fun i _ => π i) ?_ ?_ ?_ ?_
              · intro i hi
                exact perm_mem_of_out_fix hπ_out hi
              · intro i _ j _ h; exact π.injective h
              · intro j hj
                refine ⟨π⁻¹ j, ?_, π.apply_symm_apply j⟩
                by_contra hnot
                have hfix := hπ_out (π⁻¹ j) hnot
                rw [show π (π⁻¹ j) = j from π.apply_symm_apply j] at hfix
                exact hnot (hfix ▸ hj)
              · intro _ _; rfl
          have hslots : (∑ p ∈ Slots S, Finsupp.single (toW w p) 1) =
              ∑ p : { p : AllSlots // p ∈ Slots S }, Finsupp.single (w p) 1 := by
            rw [← Finset.sum_coe_sort (Slots S)]
            refine Finset.sum_congr rfl fun p _ => ?_
            simp [toW, p.2]
          rw [hsdiff, hslots, add_comm]
        have hprodA_toW : (∏ p : AllSlots, Amat p.1 (toW w p)) =
            (∏ i ∈ S, Amat i (π i)) * ∏ p : { p : AllSlots // p ∈ Slots S }, Amat p.1.1 (w p) := by
          rw [← Finset.prod_sdiff (Finset.subset_univ (Slots S))]
          congr 1
          · rw [hcomp_card, Finset.prod_map]
            have hterm : ∀ i ∈ S.attach, Amat (slotEmb i).1 (toW w (slotEmb i)) =
                Amat i.1 (π i.1) := by
              intro i _
              change Amat (slot0 i.1 (hSsub i.2)).1 (toW w (slot0 i.1 (hSsub i.2))) = Amat i.1 (π i.1)
              dsimp only [toW]
              rw [dif_neg (hslot0_not_mem i.1 i.2)]
            trans (∏ i ∈ S.attach, Amat i.1 (π i.1))
            · exact Finset.prod_congr rfl hterm
            · exact Finset.prod_attach S (fun i => Amat i (π i))
          · rw [← Finset.prod_coe_sort (Slots S)]
            refine Finset.prod_congr rfl fun p _ => ?_
            simp [toW, p.2]
        have hle : ind4 S ≤ α := (ind4_le_iff S α).mpr hSsub
        have heq_iff : (∑ p : { p : AllSlots // p ∈ Slots S }, Finsupp.single (w p) 1 = α - ind4 S) ↔
            (∑ p : AllSlots, Finsupp.single (toW w p) 1 = α) := by
          rw [hsum_single_toW]
          constructor
          · intro h; rw [h, tsub_add_cancel_of_le hle]
          · intro h; exact eq_tsub_of_add_eq h
        by_cases h1 : ∑ p : { p : AllSlots // p ∈ Slots S }, Finsupp.single (w p) 1 = α - ind4 S
        · have h2 := heq_iff.mp h1
          rw [if_pos h1, if_pos h2, hprodA_toW]
        · have h2 : ¬ (∑ p : AllSlots, Finsupp.single (toW w p) 1 = α) :=
            fun h => h1 (heq_iff.mpr h)
          rw [if_neg h1, if_neg h2, mul_zero]
    have hinner : ∀ S ∈ α.support.powerset,
        (∑ π : Equiv.Perm (Fin 4) with (∀ i ∉ S, π i = i),
          ((Equiv.Perm.sign π : ℤ) : ℚ) * (-1 : ℚ) ^ S.card * (∏ i ∈ S, Amat i (π i)) *
            macSeries.coeff (α - ind4 S)) =
        ∑ W : AllSlots → Fin 4,
          if (∑ p : AllSlots, Finsupp.single (W p) 1 = α) then
            (∏ p : AllSlots, Amat p.1 (W p)) *
              ∑ π : Equiv.Perm (Fin 4) with
                (∀ i ∉ S, π i = i) ∧ (∀ i : Fin 4, ∀ (hi : i ∈ α.support), i ∈ S → W (slot0 i hi) = π i),
                ((Equiv.Perm.sign π : ℤ) : ℚ) * (-1 : ℚ) ^ S.card
          else 0 := by
      intro S hS
      have hterm : ∀ π : Equiv.Perm (Fin 4), (∀ i ∉ S, π i = i) →
          ((Equiv.Perm.sign π : ℤ) : ℚ) * (-1 : ℚ) ^ S.card * (∏ i ∈ S, Amat i (π i)) *
            macSeries.coeff (α - ind4 S) =
          ∑ W : AllSlots → Fin 4,
            if (∑ p : AllSlots, Finsupp.single (W p) 1 = α) then
              if (∀ i : Fin 4, ∀ (hi : i ∈ α.support), i ∈ S → W (slot0 i hi) = π i) then
                (∏ p : AllSlots, Amat p.1 (W p)) * (((Equiv.Perm.sign π : ℤ) : ℚ) * (-1 : ℚ) ^ S.card)
              else 0
            else 0 := by
        intro π hπ
        rw [mul_assoc, hreidx S hS π hπ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun W _ => ?_
        split_ifs <;> ring
      rw [Finset.sum_congr rfl (fun π hπ => hterm π (Finset.mem_filter.mp hπ).2)]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun W _ => ?_
      split_ifs with hW
      · rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun π _ => ?_
        by_cases ha : ∀ i ∉ S, π i = i
        · by_cases hb : ∀ i : Fin 4, ∀ (hi : i ∈ α.support), i ∈ S → W (slot0 i hi) = π i
          · rw [if_pos ha, if_pos hb, if_pos ⟨ha, hb⟩]
          · rw [if_pos ha, if_neg hb, if_neg (fun h => hb h.2)]
        · rw [if_neg ha, if_neg (fun h => ha h.1)]
      · simp
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_eq_zero fun W _ => ?_
    split_ifs with hW
    · rw [← Finset.mul_sum]
      let f : Fin 4 → Fin 4 := fun i => if hi : i ∈ α.support then W (slot0 i hi) else i
      have hf : ∀ i ∈ α.support, f i ∈ α.support := by
        intro i hi
        dsimp only [f]
        rw [dif_pos hi]
        rw [Finsupp.mem_support_iff, ← hW]
        simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
        have hge : 1 ≤ ∑ p : AllSlots, if W p = W (slot0 i hi) then 1 else 0 := by
          have hmem : slot0 i hi ∈ (Finset.univ : Finset AllSlots) := Finset.mem_univ _
          calc
            1 = (if W (slot0 i hi) = W (slot0 i hi) then 1 else 0) := by simp
            _ ≤ ∑ p : AllSlots, if W p = W (slot0 i hi) then 1 else 0 :=
              Finset.single_le_sum (f := fun p : AllSlots => if W p = W (slot0 i hi) then 1 else 0)
                (fun _ _ => Nat.zero_le _) hmem
        omega
      have hzero := inner_sum_eq_zero α.support hT f hf
      have heq_sum :
          (∑ S ∈ α.support.powerset,
            ∑ π : Equiv.Perm (Fin 4) with
              (∀ i ∉ S, π i = i) ∧ (∀ i : Fin 4, ∀ (hi : i ∈ α.support), i ∈ S → W (slot0 i hi) = π i),
              ((Equiv.Perm.sign π : ℤ) : ℚ) * (-1 : ℚ) ^ S.card) =
          ∑ S ∈ α.support.powerset,
            ∑ π : Equiv.Perm (Fin 4) with (∀ i ∉ S, π i = i) ∧ (∀ i ∈ S, π i = f i),
              ((Equiv.Perm.sign π : ℤ) : ℚ) * (-1 : ℚ) ^ S.card := by
        refine Finset.sum_congr rfl fun S hS => ?_
        have hSsub : S ⊆ α.support := Finset.mem_powerset.mp hS
        congr 1
        ext π
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_congr_right_iff]
        intro _
        constructor
        · intro h i hiS
          have hiα := hSsub hiS
          dsimp only [f]
          rw [dif_pos hiα, h i hiα hiS]
        · intro h i hiα hiS
          have := h i hiS
          dsimp only [f] at this
          rw [dif_pos hiα] at this
          exact this.symm
      rw [heq_sum, hzero, mul_zero]
    · simp

private lemma inv_den_eq_macSeries : den⁻¹ = macSeries := by
  have hcc : MvPowerSeries.constantCoeff den ≠ 0 := by
    simp [den]
  rw [MvPowerSeries.inv_eq_iff_mul_eq_one hcc, mul_comm]
  exact den_mul_macSeries_eq_one

private noncomputable def evalT1 : MvPolynomial (Fin 4) ℚ →ₐ[ℚ] MvPolynomial (Fin 3) ℚ :=
  MvPolynomial.aeval fun i : Fin 4 =>
    if h : i.1 < 3 then MvPolynomial.X ⟨i.1, h⟩ else 1

private noncomputable def deg3f (n : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun _ : Fin 3 => n

private noncomputable def deg4f (n : ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun _ : Fin 4 => n

private lemma evalT1_Lprod (n : ℕ) :
    evalT1 (∏ i : Fin 4, Lform i ^ n) =
      (MvPolynomial.map (Int.castRingHom ℚ) P) ^ n := by
  rw [map_prod]
  simp only [map_pow]
  rw [Finset.prod_pow]
  congr 1
  rw [Fin.prod_univ_four]
  have h0 : evalT1 (Lform 0) = MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2 + 1 := by
    simp [Lform, evalT1, Fin.sum_univ_four, Amat]
  have h1 : evalT1 (Lform 1) = MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2 - 1 := by
    simp [Lform, evalT1, Fin.sum_univ_four, Amat]; ring
  have h2 : evalT1 (Lform 2) = MvPolynomial.X 0 + MvPolynomial.X 1 - MvPolynomial.X 2 - 1 := by
    simp [Lform, evalT1, Fin.sum_univ_four, Amat]; ring
  have h3 : evalT1 (Lform 3) = MvPolynomial.X 0 - MvPolynomial.X 1 - MvPolynomial.X 2 + 1 := by
    simp [Lform, evalT1, Fin.sum_univ_four, Amat]; ring
  rw [h0, h1, h2, h3]
  simp [P]

private lemma coeff_evalT1_of_homogeneous (Q : MvPolynomial (Fin 4) ℚ) (n : ℕ)
    (hQ : Q.IsHomogeneous (4 * n)) :
    MvPolynomial.coeff (deg3f n) (evalT1 Q) = MvPolynomial.coeff (deg4f n) Q := by
  classical
  rw [Q.as_sum, map_sum, MvPolynomial.coeff_sum]
  have hterm : ∀ d ∈ Q.support,
      MvPolynomial.coeff (deg3f n) (evalT1 (MvPolynomial.monomial d (Q.coeff d))) =
        if d = deg4f n then Q.coeff d else 0 := by
    intro d hd
    have hdeg : Finsupp.weight (1 : Fin 4 → ℕ) d = 4 * n := hQ (MvPolynomial.mem_support_iff.mp hd)
    have hsum : d 0 + d 1 + d 2 + d 3 = 4 * n := by
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_four] using hdeg
    have hev : evalT1 (MvPolynomial.monomial d (Q.coeff d)) =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![d 0, d 1, d 2]) (Q.coeff d) := by
      dsimp only [evalT1]
      rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
        Finsupp.prod_fintype _ _ (fun _ => by simp)]
      have h3v : ((3 : Fin 4) : ℕ) = 3 := rfl
      simp only [Fin.prod_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, h3v, Nat.reduceLT,
        ↓reduceDIte, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, mul_one]
      rw [one_pow, mul_one, MvPolynomial.C_mul_monomial, mul_one]
      refine congrArg (fun e => MvPolynomial.monomial e (Q.coeff d)) ?_
      ext i; fin_cases i <;> simp
    rw [hev, MvPolynomial.coeff_monomial]
    have hiff : Finsupp.equivFunOnFinite.symm ![d 0, d 1, d 2] = deg3f n ↔ d = deg4f n := by
      constructor
      · intro h
        have h0 : d 0 = n := by simpa [deg3f] using congr_arg (fun f : Fin 3 →₀ ℕ => f 0) h
        have h1 : d 1 = n := by simpa [deg3f] using congr_arg (fun f : Fin 3 →₀ ℕ => f 1) h
        have h2 : d 2 = n := by simpa [deg3f] using congr_arg (fun f : Fin 3 →₀ ℕ => f 2) h
        have h3 : d 3 = n := by omega
        ext i; fin_cases i <;> simp [deg4f, h0, h1, h2, h3]
      · intro h
        subst h
        ext i; fin_cases i <;> simp [deg3f, deg4f]
    by_cases h1 : Finsupp.equivFunOnFinite.symm ![d 0, d 1, d 2] = deg3f n
    · by_cases h2 : d = deg4f n
      · rw [if_pos h1, if_pos h2]
      · exact absurd (hiff.mp h1) h2
    · by_cases h2 : d = deg4f n
      · exact absurd (hiff.mpr h2) h1
      · rw [if_neg h1, if_neg h2]
  rw [Finset.sum_congr rfl hterm]
  by_cases hmem : deg4f n ∈ Q.support
  · rw [Finset.sum_eq_single (deg4f n)]
    · simp
    · intro d _ hne; exact if_neg hne
    · intro hnot; exact absurd hmem hnot
  · rw [Finset.sum_eq_zero]
    · rw [← Q.as_sum]
      exact (MvPolynomial.notMem_support_iff.mp hmem).symm
    · intro d hd
      rw [if_neg]
      exact fun heq => hmem (heq ▸ hd)

private lemma macMahon_bridge (n : ℕ) :
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin 4 => n) den⁻¹ =
      ((MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin 3 => n) (P ^ n) : ℤ) : ℚ) := by
  rw [inv_den_eq_macSeries, macSeries_coeff]
  have hhom_L : ∀ i : Fin 4, (Lform i).IsHomogeneous 1 := by
    intro i
    refine MvPolynomial.IsHomogeneous.sum _ _ 1 fun j _ => ?_
    rw [MvPolynomial.C_mul_X_eq_monomial]
    exact MvPolynomial.isHomogeneous_monomial _ (by simp)
  have hhom_prod : (∏ i : Fin 4, Lform i ^ (deg4f n i)).IsHomogeneous (4 * n) := by
    have heq : (∑ i : Fin 4, 1 * deg4f n i) = 4 * n := by
      simp [deg4f]
    rw [← heq]
    exact MvPolynomial.IsHomogeneous.prod Finset.univ (fun i => Lform i ^ (deg4f n i))
      (fun i => 1 * deg4f n i) (fun i _ => (hhom_L i).pow _)
  have hprod_eq : (∏ i : Fin 4, Lform i ^ n) = ∏ i : Fin 4, Lform i ^ deg4f n i :=
    Finset.prod_congr rfl fun i _ => by simp [deg4f]
  change _ = Int.castRingHom ℚ (MvPolynomial.coeff (deg3f n) (P ^ n))
  rw [← MvPolynomial.coeff_map, map_pow, ← evalT1_Lprod n, hprod_eq,
    coeff_evalT1_of_homogeneous _ n hhom_prod]
  rfl

end MacMahon

section RecurrenceA

private def q2 (n k : ℚ) : ℚ :=
  12 * k ^ 2 - 32 * k ^ 3 + 16 * k ^ 4
    - 12 * n * k + 84 * n * k ^ 2 - 112 * n * k ^ 3 + 32 * n * k ^ 4
    + 3 * n ^ 2 - 60 * n ^ 2 * k + 168 * n ^ 2 * k ^ 2 - 96 * n ^ 2 * k ^ 3
    + 13 * n ^ 3 - 92 * n ^ 3 * k + 100 * n ^ 3 * k ^ 2
    + 17 * n ^ 4 - 44 * n ^ 4 * k + 7 * n ^ 5

private def F_nat (m k : ℕ) : ℕ := m.choose k * (2 * k).choose m

private noncomputable def H_rat (n k : ℕ) : ℚ :=
  ((2 * k).choose k : ℚ) / ((k : ℚ) + 1) * ((k + 1).choose (n + 1 - k) : ℚ)

private noncomputable def G_rat (n k : ℕ) : ℚ :=
  if k ≤ n + 1 then q2 (n : ℚ) (k : ℚ) * H_rat n k ^ 2 else 0

private lemma F_nat_eq (m k : ℕ) (hk : k ≤ m) :
    F_nat m k = (2 * k).choose k * k.choose (m - k) := by
  rw [F_nat, Nat.mul_comm (m.choose k), Nat.choose_mul hk, show 2 * k - k = k by omega]

private lemma centralBinom_succ_rat (k : ℕ) :
    ((2 * (k + 1)).choose (k + 1) : ℚ) * ((k : ℚ) + 1) =
      2 * (2 * (k : ℚ) + 1) * ((2 * k).choose k : ℚ) := by
  have h1 : (2 * (k + 1)).choose (k + 1) = 2 * (2 * k + 1).choose k := by
    have := centralBinom_even (k + 1) (Nat.succ_pos k)
    simpa using this
  have h2 : (2 * k).choose k * (2 * k + 1) = (2 * k + 1).choose k * (k + 1) := by
    simpa [show 2 * k + 1 - k = k + 1 by omega] using Nat.choose_mul_succ_eq (2 * k) k
  have h3 : (2 * (k + 1)).choose (k + 1) * (k + 1) = 2 * (2 * k + 1) * (2 * k).choose k := by
    rw [h1, Nat.mul_assoc, ← h2]
    ring
  exact_mod_cast h3

private lemma choose_step_rat (n j : ℕ) (hj : j + 1 ≤ n) :
    (n.choose (j + 1) : ℚ) * ((j : ℚ) + 1) = (n.choose j : ℚ) * ((n : ℚ) - (j : ℚ)) := by
  have h := Nat.choose_succ_right_eq n j
  have hq : (n.choose (j + 1) : ℚ) * ((j : ℚ) + 1) = (n.choose j : ℚ) * ((n - j : ℕ) : ℚ) := by
    exact_mod_cast h
  rw [hq, Nat.cast_sub (Nat.le_of_succ_le hj)]

private lemma choose_up_rat (n j : ℕ) (hj : j ≤ n) :
    ((n + 1).choose j : ℚ) * ((n : ℚ) + 1 - (j : ℚ)) = (n.choose j : ℚ) * ((n : ℚ) + 1) := by
  have h := Nat.choose_mul_succ_eq n j
  have hq : (n.choose j : ℚ) * ((n : ℚ) + 1) = ((n + 1).choose j : ℚ) * ((n + 1 - j : ℕ) : ℚ) := by
    exact_mod_cast h
  rw [Nat.cast_sub (by omega)] at hq
  push_cast at hq
  linarith

private lemma rec_pointwise_poly (c e r k : ℚ)
    (hr1 : r + 1 ≠ 0) (hr2 : r + 2 ≠ 0) (hkr1 : k + 1 - r ≠ 0) :
    (r + k + 1 + 1) ^ 3 * (c * (e * (k - r) * (k - r - 1) / ((r + 1) * (r + 2)))) ^ 2 -
      (2 * (r + k + 1) + 1) * (12 * (r + k + 1) ^ 2 + 12 * (r + k + 1) + 4) *
        (c * (e * (k - r) / (r + 1))) ^ 2 +
      16 * (r + k + 1) ^ 3 * (c * e) ^ 2 =
      q2 (r + k + 1) (k + 1) * (c * (2 * (2 * k + 1) * e / ((k + 1 - r) * (r + 1)))) ^ 2 -
        q2 (r + k + 1) k * (c * (e * (k - r) / ((r + 1) * (r + 2)))) ^ 2 := by
  field_simp
  simp only [q2]
  ring

private lemma F_nat_eq_zero_of_two_mul_lt {m k : ℕ} (h : 2 * k < m) : F_nat m k = 0 := by
  simp [F_nat, Nat.choose_eq_zero_of_lt h]

private lemma rec_pointwise (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ n + 1) :
    ((n : ℚ) + 1) ^ 3 * (F_nat (n + 1) k : ℚ) ^ 2
      - (2 * (n : ℚ) + 1) * (12 * (n : ℚ) ^ 2 + 12 * (n : ℚ) + 4) * (F_nat n k : ℚ) ^ 2
      + 16 * (n : ℚ) ^ 3 * (F_nat (n - 1) k : ℚ) ^ 2
    = G_rat n (k + 1) - G_rat n k := by
  by_cases hkn1 : k = n + 1
  · subst k
    have hfn : F_nat n (n + 1) = 0 := by simp [F_nat]
    have hfnm1 : F_nat (n - 1) (n + 1) = 0 := by
      simp [F_nat, Nat.choose_eq_zero_of_lt (by omega : n - 1 < n + 1)]
    have hfnp1 : F_nat (n + 1) (n + 1) = (2 * (n + 1)).choose (n + 1) := by simp [F_nat]
    have hGn2 : G_rat n (n + 2) = 0 := by simp [G_rat]
    have hGn1 : G_rat n (n + 1) = q2 (n : ℚ) ((n : ℚ) + 1) *
        (((2 * (n + 1)).choose (n + 1) : ℚ) / ((n : ℚ) + 2)) ^ 2 := by
      simp only [G_rat, le_refl, ↓reduceIte, H_rat, Nat.sub_self, Nat.choose_zero_right,
        Nat.cast_one, mul_one]
      push_cast
      ring
    rw [hfn, hfnm1, hfnp1, hGn2, hGn1]
    have hpoly : ((n : ℚ) + 1) ^ 3 = - q2 (n : ℚ) ((n : ℚ) + 1) / ((n : ℚ) + 2) ^ 2 := by
      have hne : ((n : ℚ) + 2) ≠ 0 := by positivity
      field_simp
      simp only [q2]
      ring
    simp only [Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero, add_zero]
    have hne : ((n : ℚ) + 2) ≠ 0 := by positivity
    rw [hpoly]
    field_simp
    ring
  · have hkn : k ≤ n := by omega
    by_cases hkeqn : k = n
    · subst k
      have hfnm1 : F_nat (n - 1) n = 0 := by
        simp [F_nat, Nat.choose_eq_zero_of_lt (by omega : n - 1 < n)]
      have hfn : F_nat n n = (2 * n).choose n := by simp [F_nat]
      have hfnp1 : F_nat (n + 1) n = (2 * n).choose n * n := by
        rw [F_nat_eq (n + 1) n (Nat.le_succ n), Nat.add_sub_cancel_left, Nat.choose_one_right]
      have hHnn : H_rat n n = ((2 * n).choose n : ℚ) := by
        have hne : ((n : ℚ) + 1) ≠ 0 := by positivity
        simp [H_rat, show n + 1 - n = 1 by omega]
        field_simp
      have hHn1 : H_rat n (n + 1) =
          2 * (2 * (n : ℚ) + 1) / (((n : ℚ) + 1) * ((n : ℚ) + 2)) * ((2 * n).choose n : ℚ) := by
        have hne1 : ((n : ℚ) + 1) ≠ 0 := by positivity
        have hne2 : ((n : ℚ) + 2) ≠ 0 := by positivity
        simp only [H_rat, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one]
        rw [show ((n + 1 : ℕ) : ℚ) + 1 = (n : ℚ) + 2 by push_cast; ring]
        have hc := centralBinom_succ_rat n
        rw [div_mul_eq_mul_div, div_eq_div_iff hne2 (mul_ne_zero hne1 hne2), ← mul_assoc, hc]
      simp only [G_rat, if_pos (by omega : n + 1 ≤ n + 1), if_pos (by omega : n ≤ n + 1)]
      rw [hfnm1, hfn, hfnp1, hHnn, hHn1]
      have hne1 : ((n : ℚ) + 1) ≠ 0 := by positivity
      have hne2 : ((n : ℚ) + 2) ≠ 0 := by positivity
      push_cast
      field_simp
      simp only [q2]
      ring
    · have hklt : k < n := by omega
      by_cases hlt : 2 * k + 2 < n
      · have hf1 : F_nat (n + 1) k = 0 := F_nat_eq_zero_of_two_mul_lt (by omega)
        have hf2 : F_nat n k = 0 := F_nat_eq_zero_of_two_mul_lt (by omega)
        have hf3 : F_nat (n - 1) k = 0 := F_nat_eq_zero_of_two_mul_lt (by omega)
        have hH1 : H_rat n k = 0 := by
          simp [H_rat, Nat.choose_eq_zero_of_lt (by omega : k + 1 < n + 1 - k)]
        have hH2 : H_rat n (k + 1) = 0 := by
          rw [H_rat, Nat.choose_eq_zero_of_lt (by omega : k + 1 + 1 < n + 1 - (k + 1)),
            Nat.cast_zero, mul_zero]
        simp [G_rat, hf1, hf2, hf3, hH1, hH2]
      · by_cases heq2 : 2 * k + 2 = n
        · have hf1 : F_nat (n + 1) k = 0 := F_nat_eq_zero_of_two_mul_lt (by omega)
          have hf2 : F_nat n k = 0 := F_nat_eq_zero_of_two_mul_lt (by omega)
          have hf3 : F_nat (n - 1) k = 0 := F_nat_eq_zero_of_two_mul_lt (by omega)
          have hH1 : H_rat n k = 0 := by
            simp [H_rat, Nat.choose_eq_zero_of_lt (by omega : k + 1 < n + 1 - k)]
          have hqzero : q2 (n : ℚ) ((k : ℚ) + 1) = 0 := by
            have hn' : (n : ℚ) = 2 * (k : ℚ) + 2 := by exact_mod_cast heq2.symm
            rw [hn']
            simp only [q2]
            ring
          simp [G_rat, hf1, hf2, hf3, hH1, hqzero]
        · by_cases heq1 : 2 * k + 1 = n
          · have hf1 : F_nat (n + 1) k = 0 := F_nat_eq_zero_of_two_mul_lt (by omega)
            have hf2 : F_nat n k = 0 := F_nat_eq_zero_of_two_mul_lt (by omega)
            have hf3 : F_nat (n - 1) k = (2 * k).choose k := by
              rw [F_nat_eq (n - 1) k (by omega), show n - 1 - k = k by omega, Nat.choose_self, mul_one]
            have hH1 : H_rat n k = 0 := by
              simp [H_rat, Nat.choose_eq_zero_of_lt (by omega : k + 1 < n + 1 - k)]
            have hH2 : H_rat n (k + 1) = 2 * (2 * (k : ℚ) + 1) / ((k : ℚ) + 1) * ((2 * k).choose k : ℚ) := by
              have hne1 : ((k : ℚ) + 1) ≠ 0 := by positivity
              have hne2 : ((k : ℚ) + 2) ≠ 0 := by positivity
              have hch : (k + 2).choose (n + 1 - (k + 1)) = k + 2 := by
                rw [show n + 1 - (k + 1) = k + 1 by omega]
                exact Nat.choose_succ_self_right (k + 1)
              have hc := centralBinom_succ_rat k
              simp only [H_rat]
              rw [show k + 1 + 1 = k + 2 by omega, hch,
                show ((k + 1 : ℕ) : ℚ) + 1 = (k : ℚ) + 2 by push_cast; ring]
              push_cast
              rw [div_mul_cancel₀ _ hne2]
              field_simp
              rw [hc]
            simp only [G_rat, if_pos (by omega : k + 1 ≤ n + 1), if_pos hk]
            rw [hf1, hf2, hf3, hH1, hH2]
            have hn' : (n : ℚ) = 2 * (k : ℚ) + 1 := by exact_mod_cast heq1.symm
            have hne1 : ((k : ℚ) + 1) ≠ 0 := by positivity
            rw [hn']
            push_cast
            field_simp
            simp only [q2]
            ring
          · by_cases heq0 : 2 * k = n
            · have hk1 : 1 ≤ k := by omega
              have hf1 : F_nat (n + 1) k = 0 := F_nat_eq_zero_of_two_mul_lt (by omega)
              have hf2 : F_nat n k = (2 * k).choose k := by
                rw [F_nat_eq n k (by omega), show n - k = k by omega, Nat.choose_self, mul_one]
              have hf3 : F_nat (n - 1) k = (2 * k).choose k * k := by
                rw [F_nat_eq (n - 1) k (by omega), show n - 1 - k = k - 1 by omega]
                congr 1
                obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
                rw [Nat.add_sub_cancel, Nat.choose_succ_self_right]
              have hH1 : H_rat n k = ((2 * k).choose k : ℚ) / ((k : ℚ) + 1) := by
                simp [H_rat, show n + 1 - k = k + 1 by omega]
              have hH2 : H_rat n (k + 1) = (2 * (k : ℚ) + 1) * ((2 * k).choose k : ℚ) := by
                have hne1 : ((k : ℚ) + 1) ≠ 0 := by positivity
                have hne2 : ((k : ℚ) + 2) ≠ 0 := by positivity
                have hch : 2 * ((k + 2).choose (n + 1 - (k + 1))) = (k + 2) * (k + 1) := by
                  rw [show n + 1 - (k + 1) = k by omega, ← Nat.choose_symm (by omega : k ≤ k + 2),
                    show k + 2 - k = 2 by omega, Nat.choose_two_right,
                    show k + 2 - 1 = k + 1 by omega]
                  have hdvd : 2 ∣ (k + 2) * (k + 1) := by
                    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
                    · exact dvd_mul_of_dvd_left ⟨m + 1, by ring⟩ _
                    · exact dvd_mul_of_dvd_right ⟨m + 1, by ring⟩ _
                  exact Nat.mul_div_cancel' hdvd
                have hchQ : ((k + 2).choose (n + 1 - (k + 1)) : ℚ) = ((k : ℚ) + 2) * ((k : ℚ) + 1) / 2 := by
                  have : (2 : ℚ) * ((k + 2).choose (n + 1 - (k + 1)) : ℚ) = ((k : ℚ) + 2) * ((k : ℚ) + 1) := by
                    exact_mod_cast hch
                  linarith
                have hc := centralBinom_succ_rat k
                simp only [H_rat]
                rw [show k + 1 + 1 = k + 2 by omega, hchQ,
                  show ((k + 1 : ℕ) : ℚ) + 1 = (k : ℚ) + 2 by push_cast; ring]
                calc
                  ((2 * (k + 1)).choose (k + 1) : ℚ) / ((k : ℚ) + 2) *
                      (((k : ℚ) + 2) * ((k : ℚ) + 1) / 2)
                    = (((2 * (k + 1)).choose (k + 1) : ℚ) * ((k : ℚ) + 1)) * ((k : ℚ) + 2) /
                        (((k : ℚ) + 2) * 2) := by field_simp
                  _ = (2 * (2 * (k : ℚ) + 1) * ((2 * k).choose k : ℚ)) * ((k : ℚ) + 2) /
                        (((k : ℚ) + 2) * 2) := by rw [hc]
                  _ = (2 * (k : ℚ) + 1) * ((2 * k).choose k : ℚ) := by
                        field_simp
              simp only [G_rat, if_pos (by omega : k + 1 ≤ n + 1), if_pos hk]
              rw [hf1, hf2, hf3, hH1, hH2]
              have hn' : (n : ℚ) = 2 * (k : ℚ) := by exact_mod_cast heq0.symm
              have hne1 : ((k : ℚ) + 1) ≠ 0 := by positivity
              rw [hn']
              push_cast
              field_simp
              simp only [q2]
              ring
            · have hn1_2k : n + 1 ≤ 2 * k := by omega
              have hk1 : 1 ≤ k := by omega
              let r := n - 1 - k
              have hr2 : r + 2 ≤ k := by omega
              have hn_r : n = r + k + 1 := by omega
              let C : ℚ := ((2 * k).choose k : ℚ)
              let E : ℚ := (k.choose r : ℚ)
              have hr1_ne : ((r : ℚ) + 1) ≠ 0 := by positivity
              have hr2_ne : ((r : ℚ) + 2) ≠ 0 := by positivity
              have hk1_ne : ((k : ℚ) + 1) ≠ 0 := by positivity
              have hk2_ne : ((k : ℚ) + 2) ≠ 0 := by positivity
              have hkr1_ne : ((k : ℚ) + 1 - (r : ℚ)) ≠ 0 := by
                have : (r : ℚ) + 2 ≤ (k : ℚ) := by exact_mod_cast hr2
                linarith
              have hkr_1_ne : ((k : ℚ) - (r : ℚ) - 1) ≠ 0 := by
                have : (r : ℚ) + 2 ≤ (k : ℚ) := by exact_mod_cast hr2
                linarith
              have hE1 : (k.choose (r + 1) : ℚ) = E * ((k : ℚ) - r) / ((r : ℚ) + 1) := by
                have := choose_step_rat k r (by omega)
                field_simp
                exact this
              have hE2 : (k.choose (r + 2) : ℚ) =
                  E * ((k : ℚ) - r) * ((k : ℚ) - r - 1) / (((r : ℚ) + 1) * ((r : ℚ) + 2)) := by
                have h1 := choose_step_rat k (r + 1) hr2
                rw [hE1] at h1
                push_cast at h1
                field_simp at h1 ⊢
                linarith
              have hFnm1 : (F_nat (n - 1) k : ℚ) = C * E := by
                rw [F_nat_eq (n - 1) k (by omega), show n - 1 - k = r by omega]
                push_cast; rfl
              have hFn : (F_nat n k : ℚ) = C * (E * ((k : ℚ) - r) / ((r : ℚ) + 1)) := by
                rw [F_nat_eq n k (by omega), show n - k = r + 1 by omega]
                push_cast; rw [hE1]
              have hFnp1 : (F_nat (n + 1) k : ℚ) =
                  C * (E * ((k : ℚ) - r) * ((k : ℚ) - r - 1) / (((r : ℚ) + 1) * ((r : ℚ) + 2))) := by
                rw [F_nat_eq (n + 1) k (by omega), show n + 1 - k = r + 2 by omega]
                push_cast; rw [hE2]
              have hH1 : H_rat n k =
                  C * (E * ((k : ℚ) - r) / (((r : ℚ) + 1) * ((r : ℚ) + 2))) := by
                have hu := choose_up_rat k (r + 2) hr2
                simp only [H_rat]
                rw [show n + 1 - k = r + 2 by omega]
                push_cast at hu ⊢
                rw [hE2] at hu
                field_simp
                have hmul : ((k + 1).choose (r + 2) : ℚ) * ((k : ℚ) - r - 1) * (((r : ℚ) + 1) * ((r : ℚ) + 2)) =
                    E * ((k : ℚ) - r) * ((k : ℚ) - r - 1) * ((k : ℚ) + 1) := by
                  calc
                    ((k + 1).choose (r + 2) : ℚ) * ((k : ℚ) - r - 1) * (((r : ℚ) + 1) * ((r : ℚ) + 2))
                      = (((k + 1).choose (r + 2) : ℚ) * ((k : ℚ) + 1 - ((r : ℚ) + 2))) *
                          (((r : ℚ) + 1) * ((r : ℚ) + 2)) := by ring
                    _ = (E * ((k : ℚ) - r) * ((k : ℚ) - r - 1) / (((r : ℚ) + 1) * ((r : ℚ) + 2)) *
                          ((k : ℚ) + 1)) * (((r : ℚ) + 1) * ((r : ℚ) + 2)) := by rw [hu]
                    _ = E * ((k : ℚ) - r) * ((k : ℚ) - r - 1) * ((k : ℚ) + 1) := by field_simp
                have hcancel : ((k + 1).choose (r + 2) : ℚ) * (((r : ℚ) + 1) * ((r : ℚ) + 2)) =
                    E * ((k : ℚ) - r) * ((k : ℚ) + 1) := by
                  apply mul_right_cancel₀ hkr_1_ne
                  linear_combination hmul
                linear_combination C * hcancel
              have hH2 : H_rat n (k + 1) =
                  C * (2 * (2 * (k : ℚ) + 1) * E / (((k : ℚ) + 1 - r) * ((r : ℚ) + 1))) := by
                have hu1 := choose_up_rat k (r + 1) (by omega)
                have hu2 := choose_up_rat (k + 1) (r + 1) (by omega)
                have hkr_ne : ((k : ℚ) - (r : ℚ)) ≠ 0 := by
                  have : (r : ℚ) + 2 ≤ (k : ℚ) := by exact_mod_cast hr2
                  linarith
                have hkp1_eq : ((k + 1).choose (r + 1) : ℚ) = E * ((k : ℚ) + 1) / ((r : ℚ) + 1) := by
                  apply mul_right_cancel₀ hkr_ne
                  calc
                    ((k + 1).choose (r + 1) : ℚ) * ((k : ℚ) - r)
                      = ((k + 1).choose (r + 1) : ℚ) * ((k : ℚ) + 1 - ((r + 1 : ℕ) : ℚ)) := by
                          push_cast; ring
                    _ = (k.choose (r + 1) : ℚ) * ((k : ℚ) + 1) := hu1
                    _ = (E * ((k : ℚ) - r) / ((r : ℚ) + 1)) * ((k : ℚ) + 1) := by rw [hE1]
                    _ = E * ((k : ℚ) + 1) / ((r : ℚ) + 1) * ((k : ℚ) - r) := by ring
                have hkp2_eq : ((k + 2).choose (r + 1) : ℚ) * ((k : ℚ) + 1 - r) =
                    E * ((k : ℚ) + 1) * ((k : ℚ) + 2) / ((r : ℚ) + 1) := by
                  calc
                    ((k + 2).choose (r + 1) : ℚ) * ((k : ℚ) + 1 - r)
                      = ((k + 1 + 1).choose (r + 1) : ℚ) *
                          (((k + 1 : ℕ) : ℚ) + 1 - ((r + 1 : ℕ) : ℚ)) := by
                            rw [show k + 2 = k + 1 + 1 by rfl]
                            push_cast; ring
                    _ = ((k + 1).choose (r + 1) : ℚ) * (((k + 1 : ℕ) : ℚ) + 1) := hu2
                    _ = (E * ((k : ℚ) + 1) / ((r : ℚ) + 1)) * ((k : ℚ) + 2) := by
                          rw [hkp1_eq]; push_cast; ring
                    _ = E * ((k : ℚ) + 1) * ((k : ℚ) + 2) / ((r : ℚ) + 1) := by ring
                have hc := centralBinom_succ_rat k
                have hclear : ((2 * (k + 1)).choose (k + 1) : ℚ) * ((k + 2).choose (r + 1) : ℚ) *
                    (((k : ℚ) + 1 - r) * ((r : ℚ) + 1)) =
                    C * (2 * (2 * (k : ℚ) + 1) * E) * ((k : ℚ) + 2) := by
                  calc
                    ((2 * (k + 1)).choose (k + 1) : ℚ) * ((k + 2).choose (r + 1) : ℚ) *
                        (((k : ℚ) + 1 - r) * ((r : ℚ) + 1))
                      = ((2 * (k + 1)).choose (k + 1) : ℚ) *
                          (((k + 2).choose (r + 1) : ℚ) * ((k : ℚ) + 1 - r)) * ((r : ℚ) + 1) := by ring
                    _ = ((2 * (k + 1)).choose (k + 1) : ℚ) *
                          (E * ((k : ℚ) + 1) * ((k : ℚ) + 2) / ((r : ℚ) + 1)) * ((r : ℚ) + 1) := by
                            rw [hkp2_eq]
                    _ = (((2 * (k + 1)).choose (k + 1) : ℚ) * ((k : ℚ) + 1)) * E * ((k : ℚ) + 2) := by
                          field_simp
                    _ = (2 * (2 * (k : ℚ) + 1) * C) * E * ((k : ℚ) + 2) := by rw [hc]
                    _ = C * (2 * (2 * (k : ℚ) + 1) * E) * ((k : ℚ) + 2) := by ring
                simp only [H_rat]
                rw [show n + 1 - (k + 1) = r + 1 by omega, show k + 1 + 1 = k + 2 by rfl]
                rw [show ((k + 1 : ℕ) : ℚ) + 1 = (k : ℚ) + 2 by push_cast; ring]
                rw [div_mul_eq_mul_div, ← mul_div_assoc C,
                  div_eq_div_iff hk2_ne (mul_ne_zero hkr1_ne hr1_ne)]
                exact hclear
              simp only [G_rat, if_pos (by omega : k + 1 ≤ n + 1), if_pos hk]
              rw [hFnp1, hFn, hFnm1, hH1, hH2]
              have hn' : (n : ℚ) = (r : ℚ) + (k : ℚ) + 1 := by exact_mod_cast hn_r
              rw [hn']
              push_cast
              exact rec_pointwise_poly C E (r : ℚ) (k : ℚ) hr1_ne hr2_ne hkr1_ne

private def recL (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  (n + 1 : ℤ) ^ 3 * f (n + 1) -
    (2 * (n : ℤ) + 1) * (12 * (n : ℤ) ^ 2 + 12 * (n : ℤ) + 4) * f n +
    16 * (n : ℤ) ^ 3 * f (n - 1)

private lemma sum_range_sub_self (G : ℕ → ℚ) :
    ∀ m : ℕ, ∑ k ∈ Finset.range m, (G (k + 1) - G k) = G m - G 0
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ, sum_range_sub_self G m]
    ring

private lemma recL_a (n : ℕ) (hn : 1 ≤ n) : recL (fun m => (a m : ℤ)) n = 0 := by
  have hQ : (recL (fun m => (a m : ℤ)) n : ℚ) = 0 := by
    have ha_ext : ∀ m : ℕ, m ≤ n + 1 →
        (a m : ℚ) = ∑ k ∈ Finset.range (n + 2), (F_nat m k : ℚ) ^ 2 := by
      intro m hm
      simp only [a, Nat.cast_sum, Nat.cast_pow, F_nat]
      have hsub : Finset.range (m + 1) ⊆ Finset.range (n + 2) :=
        Finset.range_subset.mpr fun _ hx => Finset.mem_range.mpr (by omega)
      refine Finset.sum_subset hsub fun k hk1 hk2 => ?_
      have hm_lt : m < k := by
        rw [Finset.mem_range] at hk1 hk2
        omega
      simp [Nat.choose_eq_zero_of_lt hm_lt]
    simp only [recL, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
      Int.cast_one, Int.cast_ofNat]
    rw [ha_ext (n + 1) (le_refl _), ha_ext n (by omega), ha_ext (n - 1) (by omega)]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    have hsum : (∑ k ∈ Finset.range (n + 2),
        (((n : ℚ) + 1) ^ 3 * (F_nat (n + 1) k : ℚ) ^ 2 -
          (2 * (n : ℚ) + 1) * (12 * (n : ℚ) ^ 2 + 12 * (n : ℚ) + 4) * (F_nat n k : ℚ) ^ 2 +
          16 * (n : ℚ) ^ 3 * (F_nat (n - 1) k : ℚ) ^ 2)) =
        ∑ k ∈ Finset.range (n + 2), (G_rat n (k + 1) - G_rat n k) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      exact rec_pointwise n k hn (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    rw [hsum, sum_range_sub_self]
    have hGtop : G_rat n (n + 2) = 0 := by simp [G_rat]
    have hGbot : G_rat n 0 = 0 := by
      simp [G_rat, H_rat, Nat.choose_eq_zero_of_lt (by omega : 1 < n + 1)]
    rw [hGtop, hGbot, sub_zero]
  exact_mod_cast hQ

end RecurrenceA

section PolyCert

private abbrev P1 := List (ℕ × ℤ)
private abbrev P2 := List (ℕ × P1)
private abbrev P3 := List (ℕ × P2)

private def addGenAux {V : Type} (addV : V → V → V)
    (k1 : ℕ) (v1 : V) (p' : List (ℕ × V)) (addP' : List (ℕ × V) → List (ℕ × V)) :
    List (ℕ × V) → List (ℕ × V)
  | [] => (k1, v1) :: p'
  | (k2, v2) :: q' =>
    if k1 == k2 then (k1, addV v1 v2) :: addP' q'
    else if k1 < k2 then (k1, v1) :: addP' ((k2, v2) :: q')
    else (k2, v2) :: addGenAux addV k1 v1 p' addP' q'

private def addGen {V : Type} (addV : V → V → V) :
    List (ℕ × V) → List (ℕ × V) → List (ℕ × V)
  | [], q => q
  | (k1, v1) :: p', q => addGenAux addV k1 v1 p' (addGen addV p') q

private def add1 : P1 → P1 → P1 := addGen (· + ·)
private def add2 : P2 → P2 → P2 := addGen add1
private def add3 : P3 → P3 → P3 := addGen add2

private def scaleShiftGen {V W : Type} (mulVS : V → W → W)
    (k : ℕ) (v : V) (q : List (ℕ × W)) : List (ℕ × W) :=
  q.map fun (k2, w2) => (k + k2, mulVS v w2)

private def mulGen {V : Type} (addV : V → V → V) (mulVV : V → V → V)
    (p q : List (ℕ × V)) : List (ℕ × V) :=
  p.foldl (fun acc (k, v) => addGen addV acc (scaleShiftGen mulVV k v q)) []

private def mul1 : P1 → P1 → P1 := mulGen (· + ·) (· * ·)
private def mul2 : P2 → P2 → P2 := mulGen add1 mul1
private def mul3 : P3 → P3 → P3 := mulGen add2 mul2

private def scale1 (s : ℤ) (p : P1) : P1 := p.map fun (k, c) => (k, s * c)
private def scale2 (s : ℤ) (p : P2) : P2 := p.map fun (k, v) => (k, scale1 s v)
private def scale3 (s : ℤ) (p : P3) : P3 := p.map fun (k, v) => (k, scale2 s v)

private def sub3 (p q : P3) : P3 := add3 p (scale3 (-1) q)

private def theta1 (p : P1) : P1 := p.map fun (k, c) => (k, c * (k : ℤ))
private def theta2 (p : P2) : P2 := p.map fun (k, v) => (k, scale1 (k : ℤ) v)
private def theta3 (r : Fin 3) (p : P3) : P3 :=
  match r with
  | 0 => p.map fun (k, v) => (k, scale2 (k : ℤ) v)
  | 1 => p.map fun (k, v) => (k, theta2 v)
  | 2 => p.map fun (k, v) => (k, v.map fun (kb, vb) => (kb, theta1 vb))

private def allZero1 : P1 → Bool
  | [] => true
  | (_, c) :: rest => (c == 0) && allZero1 rest
private def allZero2 : P2 → Bool
  | [] => true
  | (_, v) :: rest => allZero1 v && allZero2 rest
private def allZero3 : P3 → Bool
  | [] => true
  | (_, v) :: rest => allZero2 v && allZero3 rest

private noncomputable def toMvGen {V : Type} (var : Fin 3) (toR : V → MvPolynomial (Fin 3) ℤ) :
    List (ℕ × V) → MvPolynomial (Fin 3) ℤ
  | [] => 0
  | (k, v) :: rest => MvPolynomial.X var ^ k * toR v + toMvGen var toR rest

private noncomputable def toMv1 : P1 → MvPolynomial (Fin 3) ℤ := toMvGen 2 MvPolynomial.C
private noncomputable def toMv2 : P2 → MvPolynomial (Fin 3) ℤ := toMvGen 1 toMv1
private noncomputable def toMv3 : P3 → MvPolynomial (Fin 3) ℤ := toMvGen 0 toMv2

private lemma toMvGen_addGenAux {V : Type} (var : Fin 3) (toR : V → MvPolynomial (Fin 3) ℤ)
    (addV : V → V → V) (hadd : ∀ v1 v2, toR (addV v1 v2) = toR v1 + toR v2)
    (k1 : ℕ) (v1 : V) (p' : List (ℕ × V)) (addP' : List (ℕ × V) → List (ℕ × V))
    (hp' : ∀ q, toMvGen var toR (addP' q) = toMvGen var toR p' + toMvGen var toR q)
    (q : List (ℕ × V)) :
    toMvGen var toR (addGenAux addV k1 v1 p' addP' q) =
      MvPolynomial.X var ^ k1 * toR v1 + toMvGen var toR p' + toMvGen var toR q := by
  induction q with
  | nil => simp [addGenAux, toMvGen]
  | cons hd tl ih =>
    rcases hd with ⟨k2, v2⟩
    dsimp only [addGenAux]
    split_ifs with heq hlt
    · have hk : k1 = k2 := beq_iff_eq.mp heq
      subst hk
      simp only [toMvGen, hp', hadd, mul_add]
      ring
    · simp only [toMvGen, hp']
      ring
    · simp only [toMvGen, ih]
      ring

private lemma toMvGen_addGen {V : Type} (var : Fin 3) (toR : V → MvPolynomial (Fin 3) ℤ)
    (addV : V → V → V) (hadd : ∀ v1 v2, toR (addV v1 v2) = toR v1 + toR v2)
    (p q : List (ℕ × V)) :
    toMvGen var toR (addGen addV p q) = toMvGen var toR p + toMvGen var toR q := by
  induction p generalizing q with
  | nil => simp [addGen, toMvGen]
  | cons hd tl ih =>
    rcases hd with ⟨k1, v1⟩
    simpa [addGen, toMvGen] using toMvGen_addGenAux var toR addV hadd k1 v1 tl (addGen addV tl) ih q

private lemma toMv1_add1 (p q : P1) : toMv1 (add1 p q) = toMv1 p + toMv1 q :=
  toMvGen_addGen 2 MvPolynomial.C (· + ·) (fun _ _ => map_add _ _ _) p q

private lemma toMv2_add2 (p q : P2) : toMv2 (add2 p q) = toMv2 p + toMv2 q :=
  toMvGen_addGen 1 toMv1 add1 toMv1_add1 p q

private lemma toMv3_add3 (p q : P3) : toMv3 (add3 p q) = toMv3 p + toMv3 q :=
  toMvGen_addGen 0 toMv2 add2 toMv2_add2 p q

private lemma toMvGen_scaleShiftGen {V : Type} (var : Fin 3) (toR : V → MvPolynomial (Fin 3) ℤ)
    (mulVV : V → V → V) (hmul : ∀ v w, toR (mulVV v w) = toR v * toR w)
    (k : ℕ) (v : V) (q : List (ℕ × V)) :
    toMvGen var toR (scaleShiftGen mulVV k v q) =
      (MvPolynomial.X var ^ k * toR v) * toMvGen var toR q := by
  induction q with
  | nil => simp [scaleShiftGen, toMvGen]
  | cons hd tl ih =>
    rcases hd with ⟨k2, w2⟩
    simp only [scaleShiftGen, List.map_cons, toMvGen] at ih ⊢
    rw [hmul, ih, pow_add]
    ring

private lemma toMvGen_mulGen_aux {V : Type} (var : Fin 3) (toR : V → MvPolynomial (Fin 3) ℤ)
    (addV : V → V → V) (mulVV : V → V → V)
    (hadd : ∀ v1 v2, toR (addV v1 v2) = toR v1 + toR v2)
    (hmul : ∀ v w, toR (mulVV v w) = toR v * toR w)
    (p q acc : List (ℕ × V)) :
    toMvGen var toR (p.foldl (fun a (k, v) => addGen addV a (scaleShiftGen mulVV k v q)) acc) =
      toMvGen var toR acc + toMvGen var toR p * toMvGen var toR q := by
  induction p generalizing acc with
  | nil => simp [toMvGen]
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [List.foldl_cons, toMvGen, ih, toMvGen_addGen var toR addV hadd,
      toMvGen_scaleShiftGen var toR mulVV hmul]
    ring

private lemma toMvGen_mulGen {V : Type} (var : Fin 3) (toR : V → MvPolynomial (Fin 3) ℤ)
    (addV : V → V → V) (mulVV : V → V → V)
    (hadd : ∀ v1 v2, toR (addV v1 v2) = toR v1 + toR v2)
    (hmul : ∀ v w, toR (mulVV v w) = toR v * toR w)
    (p q : List (ℕ × V)) :
    toMvGen var toR (mulGen addV mulVV p q) = toMvGen var toR p * toMvGen var toR q := by
  simpa [mulGen, toMvGen] using toMvGen_mulGen_aux var toR addV mulVV hadd hmul p q []

private lemma toMv1_mul1 (p q : P1) : toMv1 (mul1 p q) = toMv1 p * toMv1 q :=
  toMvGen_mulGen 2 MvPolynomial.C (· + ·) (· * ·) (fun _ _ => map_add _ _ _) (fun _ _ => map_mul _ _ _) p q

private lemma toMv2_mul2 (p q : P2) : toMv2 (mul2 p q) = toMv2 p * toMv2 q :=
  toMvGen_mulGen 1 toMv1 add1 mul1 toMv1_add1 toMv1_mul1 p q

private lemma toMv3_mul3 (p q : P3) : toMv3 (mul3 p q) = toMv3 p * toMv3 q :=
  toMvGen_mulGen 0 toMv2 add2 mul2 toMv2_add2 toMv2_mul2 p q

private lemma toMvGen_scale {V : Type} (var : Fin 3) (toR : V → MvPolynomial (Fin 3) ℤ)
    (scV : ℤ → V → V) (hsc : ∀ s v, toR (scV s v) = MvPolynomial.C s * toR v)
    (s : ℤ) (p : List (ℕ × V)) :
    toMvGen var toR (p.map fun (k, v) => (k, scV s v)) = MvPolynomial.C s * toMvGen var toR p := by
  induction p with
  | nil => simp [toMvGen]
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [List.map_cons, toMvGen] at ih ⊢
    rw [hsc, ih]
    ring

private lemma toMv1_scale1 (s : ℤ) (p : P1) : toMv1 (scale1 s p) = MvPolynomial.C s * toMv1 p :=
  toMvGen_scale 2 MvPolynomial.C (· * ·) (fun _ _ => map_mul _ _ _) s p

private lemma toMv2_scale2 (s : ℤ) (p : P2) : toMv2 (scale2 s p) = MvPolynomial.C s * toMv2 p :=
  toMvGen_scale 1 toMv1 scale1 toMv1_scale1 s p

private lemma toMv3_scale3 (s : ℤ) (p : P3) : toMv3 (scale3 s p) = MvPolynomial.C s * toMv3 p :=
  toMvGen_scale 0 toMv2 scale2 toMv2_scale2 s p

private lemma toMv3_sub3 (p q : P3) : toMv3 (sub3 p q) = toMv3 p - toMv3 q := by
  rw [sub3, toMv3_add3, toMv3_scale3, map_neg, map_one]
  ring

private lemma pderiv_toMvGen_ne {V : Type} (r var : Fin 3) (hr : r ≠ var)
    (toR : V → MvPolynomial (Fin 3) ℤ) (hpd : ∀ v, MvPolynomial.pderiv r (toR v) = 0)
    (p : List (ℕ × V)) :
    MvPolynomial.pderiv r (toMvGen var toR p) = 0 := by
  induction p with
  | nil => simp [toMvGen]
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [toMvGen, map_add, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow,
      MvPolynomial.pderiv_X_of_ne hr.symm, mul_zero, zero_mul, hpd, zero_add, ih]

private lemma pderiv_toMv1_ne (r : Fin 3) (hr : r ≠ 2) (p : P1) :
    MvPolynomial.pderiv r (toMv1 p) = 0 :=
  pderiv_toMvGen_ne r 2 hr MvPolynomial.C (fun _ => MvPolynomial.pderiv_C) p

private lemma pderiv_toMv2_zero (p : P2) : MvPolynomial.pderiv 0 (toMv2 p) = 0 :=
  pderiv_toMvGen_ne 0 1 (by decide) toMv1 (pderiv_toMv1_ne 0 (by decide)) p

private lemma X_mul_pderiv_toMvGen_self {V : Type} (var : Fin 3) (toR : V → MvPolynomial (Fin 3) ℤ)
    (hpd : ∀ v, MvPolynomial.pderiv var (toR v) = 0)
    (scV : ℕ → V → V) (hsc : ∀ k v, toR (scV k v) = MvPolynomial.C (k : ℤ) * toR v)
    (p : List (ℕ × V)) :
    MvPolynomial.X var * MvPolynomial.pderiv var (toMvGen var toR p) =
      toMvGen var toR (p.map fun (k, v) => (k, scV k v)) := by
  induction p with
  | nil => simp [toMvGen]
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [toMvGen, List.map_cons, map_add, mul_add, MvPolynomial.pderiv_mul,
      MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self, mul_one, hpd, mul_zero, add_zero, ih,
      hsc]
    congr 1
    cases k with
    | zero => simp
    | succ m =>
      rw [pow_succ']
      have hcast : ((m + 1 : ℕ) : MvPolynomial (Fin 3) ℤ) = MvPolynomial.C ((m + 1 : ℕ) : ℤ) := by
        simp
      rw [hcast]
      rw [Nat.add_sub_cancel]
      ring

private lemma X_mul_pderiv_toMvGen_other {V : Type} (r var : Fin 3) (hr : r ≠ var)
    (toR : V → MvPolynomial (Fin 3) ℤ)
    (recV : V → V) (hrec : ∀ v, MvPolynomial.X r * MvPolynomial.pderiv r (toR v) = toR (recV v))
    (p : List (ℕ × V)) :
    MvPolynomial.X r * MvPolynomial.pderiv r (toMvGen var toR p) =
      toMvGen var toR (p.map fun (k, v) => (k, recV v)) := by
  induction p with
  | nil => simp [toMvGen]
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [toMvGen, List.map_cons, map_add, mul_add, MvPolynomial.pderiv_mul,
      MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_of_ne hr.symm, mul_zero, zero_mul, zero_add,
      ih]
    congr 1
    rw [← hrec v]
    ring

private lemma toMv1_theta1 (p : P1) :
    toMv1 (theta1 p) = MvPolynomial.X 2 * MvPolynomial.pderiv 2 (toMv1 p) := by
  simpa [theta1, toMv1] using (X_mul_pderiv_toMvGen_self 2 MvPolynomial.C (fun _ => MvPolynomial.pderiv_C)
    (fun k c => c * (k : ℤ)) (fun k c => by simp [mul_comm]) p).symm

private lemma toMv2_theta2 (p : P2) :
    toMv2 (theta2 p) = MvPolynomial.X 1 * MvPolynomial.pderiv 1 (toMv2 p) := by
  simpa [theta2, toMv2] using (X_mul_pderiv_toMvGen_self 1 toMv1 (pderiv_toMv1_ne 1 (by decide))
    (fun k v => scale1 (k : ℤ) v) (fun k v => toMv1_scale1 (k : ℤ) v) p).symm

private lemma toMv3_theta3 (r : Fin 3) (p : P3) :
    toMv3 (theta3 r p) = MvPolynomial.X r * MvPolynomial.pderiv r (toMv3 p) := by
  fin_cases r
  · simpa [theta3, toMv3] using (X_mul_pderiv_toMvGen_self 0 toMv2 pderiv_toMv2_zero
      (fun k v => scale2 (k : ℤ) v) (fun k v => toMv2_scale2 (k : ℤ) v) p).symm
  · simpa [theta3, toMv3] using (X_mul_pderiv_toMvGen_other 1 0 (by decide) toMv2 theta2
      (fun v => (toMv2_theta2 v).symm) p).symm
  · have h2 : ∀ v : P2, MvPolynomial.X 2 * MvPolynomial.pderiv 2 (toMv2 v) =
        toMv2 (v.map fun (kb, vb) => (kb, theta1 vb)) :=
      fun v => X_mul_pderiv_toMvGen_other 2 1 (by decide) toMv1 theta1
        (fun x => (toMv1_theta1 x).symm) v
    simpa [theta3, toMv3] using (X_mul_pderiv_toMvGen_other 2 0 (by decide) toMv2
      (fun v => v.map fun (kb, vb) => (kb, theta1 vb)) h2 p).symm

private lemma toMvGen_eq_zero_of_all {V : Type} (var : Fin 3) (toR : V → MvPolynomial (Fin 3) ℤ)
    (allZ : V → Bool) (hall : ∀ v, allZ v = true → toR v = 0) :
    ∀ p : List (ℕ × V), (p.foldr (fun (_, v) b => allZ v && b) true) = true →
      toMvGen var toR p = 0
  | [], _ => rfl
  | (k, v) :: rest, h => by
    simp only [List.foldr_cons, Bool.and_eq_true] at h
    simp only [toMvGen, hall v h.1, mul_zero, zero_add]
    exact toMvGen_eq_zero_of_all var toR allZ hall rest h.2

private lemma allZero1_foldr (p : P1) :
    allZero1 p = p.foldr (fun (_, c) b => (c == 0) && b) true := by
  induction p with
  | nil => rfl
  | cons hd tl ih => rcases hd with ⟨k, c⟩; simp [allZero1, ih]

private lemma allZero2_foldr (p : P2) :
    allZero2 p = p.foldr (fun (_, v) b => allZero1 v && b) true := by
  induction p with
  | nil => rfl
  | cons hd tl ih => rcases hd with ⟨k, v⟩; simp [allZero2, ih]

private lemma allZero3_foldr (p : P3) :
    allZero3 p = p.foldr (fun (_, v) b => allZero2 v && b) true := by
  induction p with
  | nil => rfl
  | cons hd tl ih => rcases hd with ⟨k, v⟩; simp [allZero3, ih]

private lemma toMv1_eq_zero_of_allZero1 {p : P1} (h : allZero1 p = true) : toMv1 p = 0 := by
  rw [allZero1_foldr] at h
  exact toMvGen_eq_zero_of_all 2 MvPolynomial.C (· == 0) (fun c hc => by simp [beq_iff_eq.mp hc]) p h

private lemma toMv2_eq_zero_of_allZero2 {p : P2} (h : allZero2 p = true) : toMv2 p = 0 := by
  rw [allZero2_foldr] at h
  exact toMvGen_eq_zero_of_all 1 toMv1 allZero1 (fun v hv => toMv1_eq_zero_of_allZero1 hv) p h

private lemma toMv3_eq_zero_of_allZero3 {p : P3} (h : allZero3 p = true) : toMv3 p = 0 := by
  rw [allZero3_foldr] at h
  exact toMvGen_eq_zero_of_all 0 toMv2 allZero2 (fun v hv => toMv2_eq_zero_of_allZero2 hv) p h

private lemma toMv3_eq_of_allZero3_sub {p q : P3} (h : allZero3 (sub3 p q) = true) :
    toMv3 p = toMv3 q := by
  have h0 := toMv3_eq_zero_of_allZero3 h
  rw [toMv3_sub3, sub_eq_zero] at h0
  exact h0

private def xP3 : P3 := [(1, [(0, [(0, 1)])])]
private def yP3 : P3 := [(0, [(1, [(0, 1)])])]
private def zP3 : P3 := [(0, [(0, [(1, 1)])])]
private def oneP3 : P3 := [(0, [(0, [(0, 1)])])]
private def xyzP3 : P3 := [(1, [(1, [(1, 1)])])]
private def xyz2P3 : P3 := [(2, [(2, [(2, 1)])])]

private def PP3 : P3 :=
  let f0 := add3 (add3 xP3 yP3) (add3 zP3 oneP3)
  let f1 := add3 (add3 xP3 yP3) (sub3 zP3 oneP3)
  let f2 := add3 (add3 xP3 yP3) (sub3 (scale3 (-1) zP3) oneP3)
  let f3 := add3 (sub3 xP3 yP3) (sub3 oneP3 zP3)
  mul3 (mul3 f0 f1) (mul3 f2 f3)

private def PLit : P3 := [
  (0, [(0, [(0, 1), (2, -2), (4, 1)]), (1, [(0, -2), (1, -2), (2, 2), (3, 2)]), (2, [(1, 4)]), (3, [(0, 2), (1, -2)]), (4, [(0, -1)])]),
  (1, [(1, [(0, -2), (1, 4), (2, -2)]), (2, [(0, 4), (1, -4)]), (3, [(0, -2)])]),
  (2, [(0, [(0, -2), (2, -2)]), (1, [(0, 2), (1, -2)])]),
  (3, [(1, [(0, 2)])]),
  (4, [(0, [(0, 1)])])
]

private def P2Lit : P3 := [
  (0, [(0, [(0, 1), (2, -4), (4, 6), (6, -4), (8, 1)]), (1, [(0, -4), (1, -4), (2, 12), (3, 12), (4, -12), (5, -12), (6, 4), (7, 4)]), (2, [(0, 4), (1, 16), (2, -4), (3, -32), (4, -4), (5, 16), (6, 4)]), (3, [(0, 4), (1, -20), (2, -24), (3, 24), (4, 20), (5, -4)]), (4, [(0, -10), (2, 36), (4, -10)]), (5, [(0, 4), (1, 20), (2, -20), (3, -4)]), (6, [(0, 4), (1, -16), (2, 4)]), (7, [(0, -4), (1, 4)]), (8, [(0, 1)])]),
  (1, [(1, [(0, -4), (1, 8), (2, 4), (3, -16), (4, 4), (5, 8), (6, -4)]), (2, [(0, 16), (1, -16), (2, -32), (3, 32), (4, 16), (5, -16)]), (3, [(0, -20), (1, -16), (2, 72), (3, -16), (4, -20)]), (4, [(1, 64), (2, -64)]), (5, [(0, 20), (1, -56), (2, 20)]), (6, [(0, -16), (1, 16)]), (7, [(0, 4)])]),
  (2, [(0, [(0, -4), (2, 4), (4, 4), (6, -4)]), (1, [(0, 12), (1, 4), (2, -8), (3, 8), (4, -4), (5, -12)]), (2, [(0, -4), (1, -32), (2, 40), (3, -32), (4, -4)]), (3, [(0, -24), (1, 72), (2, -72), (3, 24)]), (4, [(0, 36), (1, -64), (2, 36)]), (5, [(0, -20), (1, 20)]), (6, [(0, 4)])]),
  (3, [(1, [(0, 12), (1, -16), (2, 8), (3, -16), (4, 12)]), (2, [(0, -32), (1, 32), (2, -32), (3, 32)]), (3, [(0, 24), (1, -16), (2, 24)]), (5, [(0, -4)])]),
  (4, [(0, [(0, 6), (2, 4), (4, 6)]), (1, [(0, -12), (1, 4), (2, -4), (3, 12)]), (2, [(0, -4), (1, 16), (2, -4)]), (3, [(0, 20), (1, -20)]), (4, [(0, -10)])]),
  (5, [(1, [(0, -12), (1, 8), (2, -12)]), (2, [(0, 16), (1, -16)]), (3, [(0, -4)])]),
  (6, [(0, [(0, -4), (2, -4)]), (1, [(0, 4), (1, -4)]), (2, [(0, 4)])]),
  (7, [(1, [(0, 4)])]),
  (8, [(0, [(0, 1)])])
]

private def P3Lit : P3 := [
  (0, [(0, [(0, 1), (2, -6), (4, 15), (6, -20), (8, 15), (10, -6), (12, 1)]), (1, [(0, -6), (1, -6), (2, 30), (3, 30), (4, -60), (5, -60), (6, 60), (7, 60), (8, -30), (9, -30), (10, 6), (11, 6)]), (2, [(0, 12), (1, 36), (2, -36), (3, -144), (4, 24), (5, 216), (6, 24), (7, -144), (8, -36), (9, 36), (10, 12)]), (3, [(0, -2), (1, -78), (2, -72), (3, 232), (4, 228), (5, -228), (6, -232), (7, 72), (8, 78), (9, 2)]), (4, [(0, -27), (1, 48), (2, 252), (3, -48), (4, -450), (5, -48), (6, 252), (7, 48), (8, -27)]), (5, [(0, 36), (1, 84), (2, -252), (3, -300), (4, 300), (5, 252), (6, -84), (7, -36)]), (6, [(1, -168), (3, 400), (5, -168)]), (7, [(0, -36), (1, 84), (2, 216), (3, -216), (4, -84), (5, 36)]), (8, [(0, 27), (1, 48), (2, -198), (3, 48), (4, 27)]), (9, [(0, 2), (1, -78), (2, 78), (3, -2)]), (10, [(0, -12), (1, 36), (2, -12)]), (11, [(0, 6), (1, -6)]), (12, [(0, -1)])]),
  (1, [(1, [(0, -6), (1, 12), (2, 18), (3, -48), (4, -12), (5, 72), (6, -12), (7, -48), (8, 18), (9, 12), (10, -6)]), (2, [(0, 36), (1, -36), (2, -144), (3, 144), (4, 216), (5, -216), (6, -144), (7, 144), (8, 36), (9, -36)]), (3, [(0, -78), (1, -48), (2, 408), (3, 48), (4, -660), (5, 48), (6, 408), (7, -48), (8, -78)]), (4, [(0, 48), (1, 336), (2, -432), (3, -720), (4, 720), (5, 432), (6, -336), (7, -48)]), (5, [(0, 84), (1, -504), (2, -180), (3, 1200), (4, -180), (5, -504), (6, 84)]), (6, [(0, -168), (1, 168), (2, 912), (3, -912), (4, -168), (5, 168)]), (7, [(0, 84), (1, 336), (2, -936), (3, 336), (4, 84)]), (8, [(0, 48), (1, -432), (2, 432), (3, -48)]), (9, [(0, -78), (1, 204), (2, -78)]), (10, [(0, 36), (1, -36)]), (11, [(0, -6)])]),
  (2, [(0, [(0, -6), (2, 18), (4, -12), (6, -12), (8, 18), (10, -6)]), (1, [(0, 30), (1, 18), (2, -72), (3, -24), (4, 36), (5, -36), (6, 24), (7, 72), (8, -18), (9, -30)]), (2, [(0, -36), (1, -144), (2, 144), (3, 144), (4, -216), (5, 144), (6, 144), (7, -144), (8, -36)]), (3, [(0, -72), (1, 408), (2, -72), (3, -552), (4, 552), (5, 72), (6, -408), (7, 72)]), (4, [(0, 252), (1, -432), (2, -540), (3, 1248), (4, -540), (5, -432), (6, 252)]), (5, [(0, -252), (1, -180), (2, 1512), (3, -1512), (4, 180), (5, 252)]), (6, [(1, 912), (2, -1728), (3, 912)]), (7, [(0, 216), (1, -936), (2, 936), (3, -216)]), (8, [(0, -198), (1, 432), (2, -198)]), (9, [(0, 78), (1, -78)]), (10, [(0, -12)])]),
  (3, [(1, [(0, 30), (1, -48), (2, -24), (3, 48), (4, -12), (5, 48), (6, -24), (7, -48), (8, 30)]), (2, [(0, -144), (1, 144), (2, 144), (3, -144), (4, 144), (5, -144), (6, -144), (7, 144)]), (3, [(0, 232), (1, 48), (2, -552), (3, 544), (4, -552), (5, 48), (6, 232)]), (4, [(0, -48), (1, -720), (2, 1248), (3, -1248), (4, 720), (5, 48)]), (5, [(0, -300), (1, 1200), (2, -1512), (3, 1200), (4, -300)]), (6, [(0, 400), (1, -912), (2, 912), (3, -400)]), (7, [(0, -216), (1, 336), (2, -216)]), (8, [(0, 48), (1, -48)]), (9, [(0, -2)])]),
  (4, [(0, [(0, 15), (2, -12), (4, -6), (6, -12), (8, 15)]), (1, [(0, -60), (1, -12), (2, 36), (3, -12), (4, 12), (5, -36), (6, 12), (7, 60)]), (2, [(0, 24), (1, 216), (2, -216), (3, 144), (4, -216), (5, 216), (6, 24)]), (3, [(0, 228), (1, -660), (2, 552), (3, -552), (4, 660), (5, -228)]), (4, [(0, -450), (1, 720), (2, -540), (3, 720), (4, -450)]), (5, [(0, 300), (1, -180), (2, 180), (3, -300)]), (6, [(1, -168)]), (7, [(0, -84), (1, 84)]), (8, [(0, 27)])]),
  (5, [(1, [(0, -60), (1, 72), (2, -36), (3, 48), (4, -36), (5, 72), (6, -60)]), (2, [(0, 216), (1, -216), (2, 144), (3, -144), (4, 216), (5, -216)]), (3, [(0, -228), (1, 48), (2, 72), (3, 48), (4, -228)]), (4, [(0, -48), (1, 432), (2, -432), (3, 48)]), (5, [(0, 252), (1, -504), (2, 252)]), (6, [(0, -168), (1, 168)]), (7, [(0, 36)])]),
  (6, [(0, [(0, -20), (2, -12), (4, -12), (6, -20)]), (1, [(0, 60), (1, -12), (2, 24), (3, -24), (4, 12), (5, -60)]), (2, [(0, 24), (1, -144), (2, 144), (3, -144), (4, 24)]), (3, [(0, -232), (1, 408), (2, -408), (3, 232)]), (4, [(0, 252), (1, -336), (2, 252)]), (5, [(0, -84), (1, 84)])]),
  (7, [(1, [(0, 60), (1, -48), (2, 72), (3, -48), (4, 60)]), (2, [(0, -144), (1, 144), (2, -144), (3, 144)]), (3, [(0, 72), (1, -48), (2, 72)]), (4, [(0, 48), (1, -48)]), (5, [(0, -36)])]),
  (8, [(0, [(0, 15), (2, 18), (4, 15)]), (1, [(0, -30), (1, 18), (2, -18), (3, 30)]), (2, [(0, -36), (1, 36), (2, -36)]), (3, [(0, 78), (1, -78)]), (4, [(0, -27)])]),
  (9, [(1, [(0, -30), (1, 12), (2, -30)]), (2, [(0, 36), (1, -36)]), (3, [(0, 2)])]),
  (10, [(0, [(0, -6), (2, -6)]), (1, [(0, 6), (1, -6)]), (2, [(0, 12)])]),
  (11, [(1, [(0, 6)])]),
  (12, [(0, [(0, 1)])])
]

private def xyzP2Lit : P3 := [
  (1, [(1, [(1, 1), (3, -4), (5, 6), (7, -4), (9, 1)]), (2, [(1, -4), (2, -4), (3, 12), (4, 12), (5, -12), (6, -12), (7, 4), (8, 4)]), (3, [(1, 4), (2, 16), (3, -4), (4, -32), (5, -4), (6, 16), (7, 4)]), (4, [(1, 4), (2, -20), (3, -24), (4, 24), (5, 20), (6, -4)]), (5, [(1, -10), (3, 36), (5, -10)]), (6, [(1, 4), (2, 20), (3, -20), (4, -4)]), (7, [(1, 4), (2, -16), (3, 4)]), (8, [(1, -4), (2, 4)]), (9, [(1, 1)])]),
  (2, [(2, [(1, -4), (2, 8), (3, 4), (4, -16), (5, 4), (6, 8), (7, -4)]), (3, [(1, 16), (2, -16), (3, -32), (4, 32), (5, 16), (6, -16)]), (4, [(1, -20), (2, -16), (3, 72), (4, -16), (5, -20)]), (5, [(2, 64), (3, -64)]), (6, [(1, 20), (2, -56), (3, 20)]), (7, [(1, -16), (2, 16)]), (8, [(1, 4)])]),
  (3, [(1, [(1, -4), (3, 4), (5, 4), (7, -4)]), (2, [(1, 12), (2, 4), (3, -8), (4, 8), (5, -4), (6, -12)]), (3, [(1, -4), (2, -32), (3, 40), (4, -32), (5, -4)]), (4, [(1, -24), (2, 72), (3, -72), (4, 24)]), (5, [(1, 36), (2, -64), (3, 36)]), (6, [(1, -20), (2, 20)]), (7, [(1, 4)])]),
  (4, [(2, [(1, 12), (2, -16), (3, 8), (4, -16), (5, 12)]), (3, [(1, -32), (2, 32), (3, -32), (4, 32)]), (4, [(1, 24), (2, -16), (3, 24)]), (6, [(1, -4)])]),
  (5, [(1, [(1, 6), (3, 4), (5, 6)]), (2, [(1, -12), (2, 4), (3, -4), (4, 12)]), (3, [(1, -4), (2, 16), (3, -4)]), (4, [(1, 20), (2, -20)]), (5, [(1, -10)])]),
  (6, [(2, [(1, -12), (2, 8), (3, -12)]), (3, [(1, 16), (2, -16)]), (4, [(1, -4)])]),
  (7, [(1, [(1, -4), (3, -4)]), (2, [(1, 4), (2, -4)]), (3, [(1, 4)])]),
  (8, [(2, [(1, 4)])]),
  (9, [(1, [(1, 1)])])
]

private def xyz2PLit : P3 := [
  (2, [(2, [(2, 1), (4, -2), (6, 1)]), (3, [(2, -2), (3, -2), (4, 2), (5, 2)]), (4, [(3, 4)]), (5, [(2, 2), (3, -2)]), (6, [(2, -1)])]),
  (3, [(3, [(2, -2), (3, 4), (4, -2)]), (4, [(2, 4), (3, -4)]), (5, [(2, -2)])]),
  (4, [(2, [(2, -2), (4, -2)]), (3, [(2, 2), (3, -2)])]),
  (5, [(3, [(2, 2)])]),
  (6, [(2, [(2, 1)])])
]

private def U0_0 : P3 := [
  (0, [(0, [(2, 40680), (3, 40680)]), (1, [(1, -29412), (2, -69624), (3, -33498), (4, 6822), (5, 108)]), (2, [(1, 73548), (2, 864), (3, 19962), (4, 432)]), (3, [(1, -44028), (2, 13140), (3, -5976), (4, 24984)]), (4, [(3, 25416)]), (5, [(1, -108)])]),
  (1, [(0, [(2, 35280)]), (1, [(2, 14454), (3, -37080)]), (2, [(0, -53640), (1, 3402), (2, 4752), (3, 504), (4, 17856)]), (3, [(1, -18342), (2, 504), (3, -22392), (4, -25344)]), (4, [(2, -4752), (3, -24912)])]),
  (2, [(0, [(2, -115632), (3, -156600)]), (1, [(1, 29196), (2, 29898), (3, 10152), (5, -108)]), (2, [(0, 74952), (1, -15462), (3, -9504), (4, 10080)]), (3, [(0, -14688), (1, 20160), (2, -9504), (3, -8496)]), (4, [(2, 10512)]), (5, [(1, 108)])]),
  (3, [(0, [(2, 18360), (3, -34272)]), (1, [(2, 2952), (3, 13212), (4, -5220)]), (2, [(1, -2448), (2, -4752), (3, 3996)]), (3, [(0, -47304), (1, 3348), (2, 6300)]), (4, [(0, 5832), (1, -2916)])]),
  (4, [(1, [(1, 324), (3, 5436)]), (2, [(2, -864)]), (3, [(1, -2916)])]),
  (6, [(1, [(1, -108)])])
]

private def U0_1 : P3 := [
  (0, [(0, [(2, 116676), (3, 116676)]), (1, [(1, -83016), (2, -120294), (3, -19638)]), (2, [(1, 113904), (2, -13050), (3, 22032)]), (3, [(1, -84528), (2, 68796), (3, 9072), (4, 16848)]), (4, [(3, 16632)])]),
  (1, [(0, [(2, -57312)]), (1, [(2, 32040), (3, -35406)]), (2, [(0, 26820), (1, 32472), (2, 33642), (3, -29124)]), (3, [(2, 35460), (3, 37800), (4, -16704)]), (4, [(3, -16920)])]),
  (2, [(0, [(2, -100512), (3, -155268)]), (1, [(1, 83016), (2, 84258), (3, 4212)]), (2, [(0, -37476), (1, -114480), (2, -12600), (3, 3312)]), (3, [(0, 40896), (1, 40680), (2, -7776), (3, 28728)])]),
  (3, [(0, [(2, 9180), (3, -51408)]), (1, [(2, 2952), (3, 6552), (4, -5220)]), (2, [(2, -5076), (3, 23688)]), (3, [(0, -9900), (1, 26100), (2, -5832)]), (4, [(0, -2916), (1, -5832)])]),
  (4, [(1, [(3, 5220)])])
]

private def U0_2 : P3 := [
  (0, [(0, [(2, 48168), (3, 48168)]), (1, [(1, -53496), (2, -16020)]), (2, [(1, 67176), (2, -432), (3, 16452)]), (3, [(1, -13680), (2, 61740), (3, 5832)])]),
  (1, [(0, [(2, -37476)]), (1, [(2, -8028)]), (2, [(0, 26820), (1, -22464), (2, -10116), (3, -16740)]), (3, [(2, 58392), (3, 14472)])]),
  (2, [(0, [(2, -21348), (3, -38484)]), (1, [(1, 53496), (2, 55044)]), (2, [(0, -37476), (1, -52164), (2, -3024), (3, -8316)]), (3, [(0, 24120), (1, 17136), (2, 16884), (3, 8640)])]),
  (3, [(0, [(3, -17136)]), (1, [(3, -6660)]), (2, [(3, 10476)]), (3, [(0, 6876), (1, 540), (2, 5832)]), (4, [(0, -2916)])])
]

private def U1_0 : P3 := [
  (0, [(0, [(0, -37476), (1, 10170), (2, -39816), (3, -30510), (4, 56920), (6, 32)]), (1, [(0, 48132), (1, 43488), (2, 134064), (3, 105081), (4, -62978), (5, 5991), (6, 64), (7, 2)]), (2, [(0, 26820), (1, -61290), (2, -115488), (3, 30232), (4, -6594), (5, -7170), (6, -1912)]), (3, [(0, -48132), (1, 4590), (2, 15912), (3, -18123), (4, 13568), (5, -3888)]), (4, [(0, 10656), (1, 3312), (2, 7776), (3, 18678), (4, -1924)]), (5, [(2, -2880), (3, 428)]), (6, [(1, -324), (2, 432)]), (7, [(1, 54)])]),
  (1, [(0, [(0, 26820), (1, -8568), (2, -17640), (3, -17136), (4, -9180), (5, 25704)]), (1, [(0, 75024), (1, -116073), (2, -16182), (3, 30533), (4, 24224), (5, -918), (6, -64)]), (2, [(0, -161802), (1, 96399), (2, -12618), (3, 22853), (4, 11982), (5, -32034)]), (3, [(0, 33066), (1, -34722), (2, 13464), (3, -28093), (4, -31496)]), (4, [(0, 38718), (1, 9819), (2, -11664), (3, 3030)]), (5, [(0, -11826), (1, -819), (2, 2880)]), (6, [(1, 324)])]),
  (2, [(0, [(0, 37476), (1, -49320), (2, -864), (3, -39150), (4, -4352), (6, 4896)]), (1, [(0, -37548), (1, 160281), (2, 3456), (3, -16926), (4, 11960), (5, 5214)]), (2, [(0, 37080), (1, -82377), (2, 2592), (3, 17147), (4, -18222)]), (3, [(0, 49194), (1, -8334), (2, -12960), (3, 22879)]), (4, [(0, -47304), (1, 28809), (2, 7776)]), (5, [(0, 17658), (1, -8001)]), (6, [(0, -2916)])]),
  (3, [(0, [(0, -26820), (1, 8568), (2, 9180), (3, -42840)]), (1, [(0, -75024), (1, 3591), (2, -504), (3, 27882), (4, -19592)]), (2, [(0, 44064), (1, -39744), (2, -2880), (3, 23305)]), (3, [(0, -67878), (1, 26379), (2, 4068)]), (4, [(0, 23490), (1, -10215)]), (5, [(0, -2916)])]),
  (4, [(0, [(1, 39150), (2, -864), (4, -5760)]), (1, [(0, -10584), (1, -16191), (2, 1728), (3, 9256)]), (2, [(0, 20736), (1, -441), (2, 6408)]), (3, [(0, -11826), (1, 2115)]), (4, [(0, 2916)])]),
  (5, [(1, [(2, 5184)]), (2, [(0, -11826), (1, 4059)]), (3, [(0, 2916)])]),
  (6, [(0, [(2, 864)])])
]

private def U1_1 : P3 := [
  (0, [(0, [(0, 8082), (1, 34254), (2, -142766), (3, -62082), (4, 106856)]), (1, [(0, -16164), (1, -65286), (2, 176031), (3, 40169), (4, -84565), (5, 43107)]), (2, [(1, 16893), (2, -138433), (3, 61625), (4, 13427), (5, -10584), (6, -1850)]), (3, [(0, 16164), (1, 25056), (2, 34895), (3, -18351), (4, 8448), (5, -3942)]), (4, [(0, -8082), (1, -10917), (2, 22413), (3, 13360), (4, -2658)]), (5, [(2, -5780), (3, -566)])]),
  (1, [(0, [(0, -24066), (1, -17136), (2, 55476), (3, -34272), (4, -13770), (5, 51408)]), (1, [(0, 50796), (1, 42453), (2, -26500), (3, 1461), (4, 53344), (5, 10800)]), (2, [(0, -17883), (1, 110466), (2, -8564), (3, -36280), (4, 7247), (5, -39474)]), (3, [(0, -65151), (1, -111771), (2, 45375), (3, -4336), (4, -28680)]), (4, [(0, 74277), (1, 31932), (2, 3025), (3, 3182)]), (5, [(0, -17973), (1, -2304), (2, -7288)])]),
  (2, [(0, [(0, -8082), (1, -92646), (2, -89156), (3, -58392), (4, -2944), (6, 5184)]), (1, [(0, 68382), (1, 172395), (2, 55015), (3, -58756), (4, 14740), (5, 5482)]), (2, [(0, -154008), (1, -216792), (2, -3322), (3, -15581), (4, -12205)]), (3, [(0, 116631), (1, 68193), (2, 2305), (3, 38616)]), (4, [(0, -23940), (1, 1899), (2, -7781)]), (5, [(0, 1017), (1, -2952)])]),
  (3, [(0, [(0, 24066), (1, 17136), (2, 13770), (3, -68544)]), (1, [(0, -29484), (1, 92727), (2, 4758), (3, 1404), (4, -11410)]), (2, [(0, -25956), (1, -56817), (2, -8946), (3, 28405)]), (3, [(0, 6039), (1, 36702), (2, 2520)]), (4, [(0, -441), (1, -8055)])]),
  (4, [(0, [(1, 58392), (2, 1216), (4, -5184)]), (1, [(0, -30906), (1, -25605), (2, 4124), (3, -298)]), (2, [(0, 21906), (1, 567), (2, 9239)]), (3, [(0, -1017), (1, 4410)])]),
  (5, [(1, [(2, 6226)]), (2, [(0, -2475), (1, 3681)])])
]

private def U1_2 : P3 := [
  (0, [(0, [(0, 13410), (1, 24084), (2, 3120), (3, 24084), (4, 31638)]), (1, [(0, -20115), (1, -30420), (2, 41040), (3, -57468), (4, -42801), (5, 28536)]), (2, [(0, -6705), (1, -11043), (2, -51513), (3, 10869), (4, 8706), (5, -3066), (6, -312)]), (3, [(0, 20115), (1, 30420), (2, 21441), (3, -8028), (4, 558), (5, -864)]), (4, [(0, -6705), (1, -13041), (2, 14742), (3, 1614), (4, -792)]), (5, [(2, -2010), (3, -240)])]),
  (1, [(0, [(0, -18738), (1, -8568), (2, -18738), (3, -17136), (5, 25704)]), (1, [(0, 6642), (1, -34362), (2, -26034), (3, 7884), (4, 34944), (5, 12582)]), (2, [(0, 31509), (1, 100719), (2, -6960), (3, -39765), (4, -2769), (5, -7788)]), (3, [(0, -40842), (1, -91089), (2, 31518), (3, -1911), (4, -4176)]), (4, [(0, 27459), (1, 22455), (2, 6495), (3, 2004)]), (5, [(0, -6030), (1, -2565), (2, -1608)])]),
  (2, [(0, [(0, -13410), (1, -43326), (2, -32790), (3, -19242), (4, -384), (6, 1152)]), (1, [(0, 43578), (1, 153864), (2, 58776), (3, -36480), (4, 96), (5, 3072)]), (2, [(0, -86274), (1, -103563), (2, -21399), (3, -25242), (4, 1488)]), (3, [(0, 46017), (1, 23985), (2, 19680), (3, 12393)]), (4, [(0, -144), (1, 288), (2, -975)]), (5, [(0, -3906), (1, -135)]), (6, [(0, 729)])]),
  (3, [(0, [(0, 18738), (1, 8568), (3, -25704)]), (1, [(0, 4014), (1, 41814), (2, -288), (3, -12582), (4, -2112)]), (2, [(0, -23994), (1, -20709), (2, -846), (3, 5502)]), (3, [(0, 19989), (1, 3375), (2, 4293)]), (4, [(0, -6093), (1, 594)]), (5, [(0, 729)])]),
  (4, [(0, [(1, 19242), (2, 384), (4, -1152)]), (1, [(0, -12807), (1, -9000), (2, -96), (3, -1920)]), (2, [(0, 5769), (1, 1440), (2, 1704)]), (3, [(0, 2448), (1, 135)]), (4, [(0, -729)])]),
  (5, [(1, [(2, 960)]), (2, [(0, 1719), (1, -594)]), (3, [(0, -729)])])
]

private def U2_0 : P3 := [
  (0, [(0, [(0, 37260), (1, -20340), (2, -95132), (3, 20340), (4, 58216), (6, -416), (8, 72)]), (1, [(0, -23202), (1, 17064), (2, 111033), (3, 43269), (4, -27259), (5, 341), (6, 448), (7, 346)]), (2, [(0, -864), (1, -154008), (2, -84060), (3, 26100), (4, -432), (5, 2304), (6, 432)]), (3, [(0, -24930), (1, 101286), (2, -29581), (3, 16539), (4, 22520), (5, 720)]), (4, [(0, 12816), (1, 6624), (2, 23298), (3, 13476), (4, -236)]), (5, [(0, -864), (1, -8424), (2, -2868), (3, -3012)]), (6, [(0, -864), (1, 5616), (2, -3456)]), (7, [(0, 864), (1, -1458)]), (8, [(0, -216)])]),
  (1, [(0, [(0, -26820), (1, 17136), (2, 36000), (3, -34272), (4, -9180), (5, 17136)]), (1, [(0, -36648), (1, 117153), (2, -52700), (3, -4387), (4, 12976), (5, -666), (6, -448)]), (2, [(0, 23364), (1, -5562), (2, -33588), (3, 5256), (4, 7848), (5, -2304)]), (3, [(0, 20853), (1, -9468), (2, 33117), (3, -1211), (4, -1244)]), (4, [(0, 38718), (1, 1062), (2, 33734), (3, -30972)]), (5, [(0, -22059), (1, 17199), (2, -36336)]), (6, [(0, 3456), (1, -5616)]), (7, [(0, -864)])]),
  (2, [(0, [(0, -36612), (1, 98640), (2, -171176), (3, -78300), (4, -3488), (6, 2016)]), (1, [(0, 16182), (1, -162009), (2, 76907), (3, -13470), (4, 5116), (5, 10)]), (2, [(0, 864), (1, 4752), (3, -4752), (4, -864)]), (3, [(0, 29781), (1, -21294), (2, 51535), (3, -12511)]), (4, [(0, -55080), (1, 76194), (2, -68374)]), (5, [(0, 30807), (1, -32643)]), (6, [(0, -6696)])]),
  (3, [(0, [(0, 26820), (1, -17136), (2, 27540), (3, -51408)]), (1, [(0, 34920), (1, -5751), (2, 642), (3, 16830), (4, -4594)]), (2, [(0, 6912), (1, -7200), (2, 4716), (3, 9828)]), (3, [(0, -62775), (1, 36639), (2, -34542)]), (4, [(0, 26406), (1, -23346)]), (5, [(0, -3510)])]),
  (4, [(0, [(0, -1296), (1, -78300), (2, -5024), (4, -4464)]), (1, [(0, 7884), (1, 15111), (2, -668), (3, 3568)]), (2, [(0, 864), (1, 2160), (2, 72)]), (3, [(0, -10233), (1, 4923)]), (4, [(0, 5076)])]),
  (5, [(1, [(0, 2592), (1, 1080), (2, 686)]), (2, [(0, -3456), (1, 6912)]), (3, [(0, 2322)])]),
  (6, [(0, [(0, 864), (2, 2592)]), (1, [(0, -864), (1, 1296)]), (2, [(0, -864)])]),
  (7, [(1, [(0, -864)])]),
  (8, [(0, [(0, -216)])])
]

private def U2_1 : P3 := [
  (0, [(0, [(0, -8298), (1, -58338), (2, -41998), (3, 58338), (4, 50624), (6, -400), (8, 72)]), (1, [(0, 34389), (1, 182862), (2, 144547), (3, -51551), (4, -34832), (5, 12853), (6, 400), (7, 340)]), (2, [(0, 12546), (1, -273942), (2, -15327), (3, 52150), (4, -8343), (5, -522), (6, -54)]), (3, [(0, -42291), (1, 171936), (2, -44750), (3, 32611), (4, 16370), (5, -414)]), (4, [(0, 4734), (1, -19710), (2, 59243), (3, 4398), (4, -1070)]), (5, [(0, -864), (1, -7020), (2, -8250), (3, -3030)]), (6, [(0, -864), (1, 5616), (2, -3240)]), (7, [(0, 864), (1, -1404)]), (8, [(0, -216)])]),
  (1, [(0, [(0, 24066), (1, 25704), (2, -19476), (3, -51408), (4, -4590), (5, 25704)]), (1, [(0, -32634), (1, -43929), (2, -11530), (3, -2427), (4, 12944), (5, 3024), (6, -400)]), (2, [(0, -99351), (1, 127179), (2, -44780), (3, 6755), (4, 135), (5, -12546)]), (3, [(0, 17487), (1, -163701), (2, 127597), (3, 22648), (4, 388)]), (4, [(0, 101169), (1, 48879), (2, 36617), (3, -24846)]), (5, [(0, -40149), (1, 8208), (2, -41808)]), (6, [(0, 3456), (1, -5616)]), (7, [(0, -864)])]),
  (2, [(0, [(0, 8946), (1, 135972), (2, -148960), (3, -77634), (4, -2656), (6, 1584)]), (1, [(0, -54216), (1, 10197), (2, 121003), (3, -40556), (4, 3484), (5, -1310)]), (2, [(0, 9144), (1, -133929), (2, 37242), (3, -7857), (4, -3375)]), (3, [(0, 78714), (1, 34965), (2, 25963), (3, 20468)]), (4, [(0, -55368), (1, 47025), (2, -54277)]), (5, [(0, 16173), (1, -21708)]), (6, [(0, -2322)])]),
  (3, [(0, [(0, -24066), (1, -25704), (2, 13770), (3, -77112)]), (1, [(0, 30906), (1, -17883), (2, 2498), (3, 2952), (4, -3250)]), (2, [(0, -25704), (1, 738), (2, -8370), (3, 38925)]), (3, [(0, -6426), (1, 52812), (2, -23661)]), (4, [(0, -3357), (1, -11835)]), (5, [(0, 1593)])]),
  (4, [(0, [(0, -1296), (1, -77634), (2, -4144), (4, -3600)]), (1, [(0, 20691), (1, 24201), (2, -1868), (3, 4786)]), (2, [(0, -9504), (1, 4329), (2, 4293)]), (3, [(0, -7785), (1, 11430)]), (4, [(0, 2160)])]),
  (5, [(1, [(0, 2592), (1, 1728), (2, -706)]), (2, [(0, 2457), (1, 1341)]), (3, [(0, -1323)])]),
  (6, [(0, [(0, 864), (2, 2160)]), (1, [(0, -864), (1, 1404)]), (2, [(0, -864)])]),
  (7, [(1, [(0, -864)])]),
  (8, [(0, [(0, -216)])])
]

private def U2_2 : P3 := [
  (0, [(0, [(0, -13464), (1, -24084), (2, 2784), (3, 24084), (4, 10758), (6, -96), (8, 18)]), (1, [(0, -6489), (1, 36072), (2, 21084), (3, -45312), (4, -14691), (5, 9156), (6, 96), (7, 84)]), (2, [(0, -6921), (1, -39285), (2, 40815), (3, 21615), (4, -9810), (5, -558)]), (3, [(0, 46719), (1, 53658), (2, -24681), (3, 14424), (4, 2346), (5, -252)]), (4, [(0, -19575), (1, -39123), (2, 35022), (3, -1086), (4, -420)]), (5, [(0, -216), (1, -1620), (2, -3006), (3, -612)]), (6, [(0, -216), (1, 1296), (2, -648)]), (7, [(0, 216), (1, -324)]), (8, [(0, -54)])]),
  (1, [(0, [(0, 18738), (1, 8568), (2, -18738), (3, -17136), (5, 8568)]), (1, [(0, 4230), (1, 3978), (2, -4542), (3, -7956), (4, 408), (5, 3978), (6, -96)]), (2, [(0, 42705), (1, 62685), (2, -39882), (3, -11967), (4, -7155), (5, -3060)]), (3, [(0, -77238), (1, -125523), (2, 92796), (3, 12915), (4, 1272)]), (4, [(0, 70317), (1, 35523), (2, 14349), (3, -2532)]), (5, [(0, -19170), (1, -4455), (2, -7848)]), (6, [(0, 864), (1, -1296)]), (7, [(0, -216)])]),
  (2, [(0, [(0, 13626), (1, 43326), (2, -31686), (3, -19242), (4, -456), (6, 288)]), (1, [(0, -6750), (1, 61920), (2, 56760), (3, -19464), (4, -408), (5, 156)]), (2, [(0, -43524), (1, -64269), (2, 38907), (3, -8766), (4, -216)]), (3, [(0, 45855), (1, 23049), (2, 25674), (3, 8499)]), (4, [(0, 4788), (1, -4392), (2, -5433)]), (5, [(0, -9180), (1, 891)]), (6, [(0, 1971)])]),
  (3, [(0, [(0, -18738), (1, -8568), (3, -25704)]), (1, [(0, -4662), (1, -4626), (2, 192), (3, -11286), (4, -24)]), (2, [(0, 108), (1, 2709), (2, 8586), (3, 12798)]), (3, [(0, 14319), (1, 1233), (2, 6399)]), (4, [(0, -6093), (1, 2052)]), (5, [(0, 945)])]),
  (4, [(0, [(0, -324), (1, -19242), (2, -816), (4, -684)]), (1, [(0, 13455), (1, 8676), (2, 528), (3, -564)]), (2, [(0, -5553), (1, -144), (2, 432)]), (3, [(0, -90), (1, 297)]), (4, [(0, -189)])]),
  (5, [(1, [(0, 648), (1, 648), (2, 336)]), (2, [(0, -2583), (1, 1890)]), (3, [(0, 945)])]),
  (6, [(0, [(0, 216), (2, 432)]), (1, [(0, -216), (1, 324)]), (2, [(0, -216)])]),
  (7, [(1, [(0, -216)])]),
  (8, [(0, [(0, -54)])])
]

private def lhsSlice (c2 c1 c0 : ℤ) : P3 :=
  add3 (add3 (scale3 c2 P3Lit) (scale3 c1 xyzP2Lit)) (scale3 c0 xyz2PLit)

private def lhs0 : P3 := lhsSlice (54 * 8) (-54 * 84) (864 * 1)
private def lhs1 : P3 := lhsSlice (54 * 12) (-54 * 164) (864 * 3)
private def lhs2 : P3 := lhsSlice (54 * 6) (-54 * 108) (864 * 3)
private def lhs3 : P3 := lhsSlice (54 * 1) (-54 * 24) (864 * 1)

private def r0Part : P3 :=
  add3 (add3 (sub3 (theta3 0 U0_0) (scale3 2 U0_0)) (sub3 (theta3 1 U1_0) (scale3 2 U1_0)))
    (sub3 (theta3 2 U2_0) (scale3 2 U2_0))
private def rhs0 : P3 := mul3 PLit r0Part

private def r1Part : P3 :=
  add3 (add3 (sub3 (sub3 (theta3 0 U0_1) (scale3 2 U0_1)) U0_0)
    (sub3 (sub3 (theta3 1 U1_1) (scale3 2 U1_1)) U1_0))
    (sub3 (sub3 (theta3 2 U2_1) (scale3 2 U2_1)) U2_0)
private def rhs1 : P3 :=
  add3 (mul3 PLit r1Part)
    (add3 (add3 (mul3 (theta3 0 PLit) U0_0) (mul3 (theta3 1 PLit) U1_0)) (mul3 (theta3 2 PLit) U2_0))

private def r2Part : P3 :=
  add3 (add3 (sub3 (sub3 (theta3 0 U0_2) (scale3 2 U0_2)) U0_1)
    (sub3 (sub3 (theta3 1 U1_2) (scale3 2 U1_2)) U1_1))
    (sub3 (sub3 (theta3 2 U2_2) (scale3 2 U2_2)) U2_1)
private def rhs2 : P3 :=
  add3 (mul3 PLit r2Part)
    (add3 (add3 (mul3 (theta3 0 PLit) U0_1) (mul3 (theta3 1 PLit) U1_1)) (mul3 (theta3 2 PLit) U2_1))

private def r3Part : P3 :=
  scale3 (-1) (add3 (add3 U0_2 U1_2) U2_2)
private def rhs3 : P3 :=
  add3 (mul3 PLit r3Part)
    (add3 (add3 (mul3 (theta3 0 PLit) U0_2) (mul3 (theta3 1 PLit) U1_2)) (mul3 (theta3 2 PLit) U2_2))

private lemma check_P : allZero3 (sub3 PP3 PLit) = true := by decide +kernel
private lemma check_P2 : allZero3 (sub3 (mul3 PLit PLit) P2Lit) = true := by decide +kernel
private lemma check_P3 : allZero3 (sub3 (mul3 PLit P2Lit) P3Lit) = true := by decide +kernel
private lemma check_x1 : allZero3 (sub3 (mul3 xyzP3 P2Lit) xyzP2Lit) = true := by decide +kernel
private lemma check_x2 : allZero3 (sub3 (mul3 xyz2P3 PLit) xyz2PLit) = true := by decide +kernel
private lemma check_0 : allZero3 (sub3 lhs0 rhs0) = true := by decide +kernel
private lemma check_1 : allZero3 (sub3 lhs1 rhs1) = true := by decide +kernel
private lemma check_2 : allZero3 (sub3 lhs2 rhs2) = true := by decide +kernel
private lemma check_3 : allZero3 (sub3 lhs3 rhs3) = true := by decide +kernel

private lemma toMv3_one : toMv3 oneP3 = 1 := by
  simp [oneP3, toMv3, toMv2, toMv1, toMvGen]

private lemma toMv3_PLit : toMv3 PLit = P := by
  have h1 : toMv3 PP3 = P := by
    have hx : toMv3 xP3 = MvPolynomial.X 0 := by simp [xP3, toMv3, toMv2, toMv1, toMvGen]
    have hy : toMv3 yP3 = MvPolynomial.X 1 := by simp [yP3, toMv3, toMv2, toMv1, toMvGen]
    have hz : toMv3 zP3 = MvPolynomial.X 2 := by simp [zP3, toMv3, toMv2, toMv1, toMvGen]
    simp only [PP3, toMv3_mul3, toMv3_add3, toMv3_sub3, toMv3_scale3, hx, hy, hz, toMv3_one]
    simp only [P, map_neg, map_one]
    ring
  rw [← toMv3_eq_of_allZero3_sub check_P, h1]

private lemma toMv3_P2Lit : toMv3 P2Lit = P ^ 2 := by
  rw [← toMv3_eq_of_allZero3_sub check_P2, toMv3_mul3, toMv3_PLit, pow_two]

private lemma toMv3_P3Lit : toMv3 P3Lit = P ^ 3 := by
  rw [← toMv3_eq_of_allZero3_sub check_P3, toMv3_mul3, toMv3_PLit, toMv3_P2Lit]; ring

private lemma toMv3_xyzP3 :
    toMv3 xyzP3 = MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun _ : Fin 3 => 1) 1 := by
  have hd : Finsupp.single (0 : Fin 3) 1 + (Finsupp.single (1 : Fin 3) 1 + Finsupp.single (2 : Fin 3) 1) =
      Finsupp.equivFunOnFinite.symm fun _ : Fin 3 => 1 := by
    ext i; fin_cases i <;> simp
  simp only [xyzP3, toMv3, toMv2, toMv1, toMvGen, pow_one, map_one, mul_one, add_zero]
  rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul,
    MvPolynomial.monomial_mul, one_mul, one_mul, hd]

private lemma toMv3_xyz2P3 :
    toMv3 xyz2P3 = MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun _ : Fin 3 => 2) 1 := by
  have hd : Finsupp.single (0 : Fin 3) 2 + (Finsupp.single (1 : Fin 3) 2 + Finsupp.single (2 : Fin 3) 2) =
      Finsupp.equivFunOnFinite.symm fun _ : Fin 3 => 2 := by
    ext i; fin_cases i <;> simp
  simp only [xyz2P3, toMv3, toMv2, toMv1, toMvGen, map_one, mul_one, add_zero, MvPolynomial.X_pow_eq_monomial]
  rw [MvPolynomial.monomial_mul, MvPolynomial.monomial_mul, one_mul, one_mul, hd]

private lemma toMv3_xyzP2Lit :
    toMv3 xyzP2Lit = MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun _ : Fin 3 => 1) 1 * P ^ 2 := by
  rw [← toMv3_eq_of_allZero3_sub check_x1, toMv3_mul3, toMv3_xyzP3, toMv3_P2Lit]

private lemma toMv3_xyz2PLit :
    toMv3 xyz2PLit = MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun _ : Fin 3 => 2) 1 * P := by
  rw [← toMv3_eq_of_allZero3_sub check_x2, toMv3_mul3, toMv3_xyz2P3, toMv3_PLit]

private noncomputable def U_mv (m : ℤ) (r : Fin 3) : MvPolynomial (Fin 3) ℤ :=
  match r with
  | 0 => toMv3 U0_0 + MvPolynomial.C m * toMv3 U0_1 + MvPolynomial.C (m ^ 2) * toMv3 U0_2
  | 1 => toMv3 U1_0 + MvPolynomial.C m * toMv3 U1_1 + MvPolynomial.C (m ^ 2) * toMv3 U1_2
  | 2 => toMv3 U2_0 + MvPolynomial.C m * toMv3 U2_1 + MvPolynomial.C (m ^ 2) * toMv3 U2_2

private lemma toMv_lhs_eq_rhs (m : ℕ) :
    MvPolynomial.C 54 * (MvPolynomial.C ((m + 2 : ℤ) ^ 3) * P ^ 3 -
      MvPolynomial.C ((2 * (m : ℤ) + 3) * (12 * (m : ℤ) ^ 2 + 36 * (m : ℤ) + 28)) *
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun _ : Fin 3 => 1) 1 * P ^ 2 +
      MvPolynomial.C (16 * (m + 1 : ℤ) ^ 3) *
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun _ : Fin 3 => 2) 1 * P) =
    ∑ r : Fin 3,
      ((MvPolynomial.X r * MvPolynomial.pderiv r (U_mv (m : ℤ) r) -
          MvPolynomial.C ((m : ℤ) + 2) * U_mv (m : ℤ) r) * P +
        MvPolynomial.C (m : ℤ) * (MvPolynomial.X r * MvPolynomial.pderiv r P) * U_mv (m : ℤ) r) := by
  have h0 := toMv3_eq_of_allZero3_sub check_0
  have h1 := toMv3_eq_of_allZero3_sub check_1
  have h2 := toMv3_eq_of_allZero3_sub check_2
  have h3 := toMv3_eq_of_allZero3_sub check_3
  have hcomb : toMv3 lhs0 + MvPolynomial.C (m : ℤ) * toMv3 lhs1 +
      MvPolynomial.C ((m : ℤ) ^ 2) * toMv3 lhs2 + MvPolynomial.C ((m : ℤ) ^ 3) * toMv3 lhs3 =
      toMv3 rhs0 + MvPolynomial.C (m : ℤ) * toMv3 rhs1 +
      MvPolynomial.C ((m : ℤ) ^ 2) * toMv3 rhs2 + MvPolynomial.C ((m : ℤ) ^ 3) * toMv3 rhs3 := by
    rw [h0, h1, h2, h3]
  simp only [lhs0, lhs1, lhs2, lhs3, rhs0, rhs1, rhs2, rhs3, lhsSlice, r0Part, r1Part, r2Part,
    r3Part, toMv3_add3, toMv3_mul3, toMv3_scale3, toMv3_sub3, toMv3_theta3, toMv3_PLit,
    toMv3_P3Lit, toMv3_xyzP2Lit, toMv3_xyz2PLit] at hcomb
  rw [Fin.sum_univ_three]
  simp only [U_mv, map_add, MvPolynomial.pderiv_C_mul]
  simp only [map_add, map_mul, map_pow, map_neg, map_ofNat, MvPolynomial.C_1] at hcomb ⊢
  linear_combination hcomb

private lemma coeff_X_mul_pderiv (r : Fin 3) (Q : MvPolynomial (Fin 3) ℤ) (α : Fin 3 →₀ ℕ) :
    MvPolynomial.coeff α (MvPolynomial.X r * MvPolynomial.pderiv r Q) =
      (α r : ℤ) * MvPolynomial.coeff α Q := by
  induction Q using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add (MvPolynomial.pderiv r), mul_add, MvPolynomial.coeff_add,
      MvPolynomial.coeff_add, hp, hq, mul_add]
  | monomial d c =>
    rw [MvPolynomial.X_mul_pderiv_monomial, MvPolynomial.coeff_smul, nsmul_eq_mul,
      MvPolynomial.coeff_monomial]
    split_ifs with h
    · subst h; rfl
    · simp

private noncomputable def b (n : ℕ) : ℤ :=
  MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin 3 => n) (P ^ n)

private def sumCoeffP1 (c0 : ℕ) : P1 → ℤ
  | [] => 0
  | (k, coef) :: rest => (if k == c0 then coef else 0) + sumCoeffP1 c0 rest

private def sumCoeffP2 (b0 c0 : ℕ) : P2 → ℤ
  | [] => 0
  | (k, v) :: rest => (if k == b0 then sumCoeffP1 c0 v else 0) + sumCoeffP2 b0 c0 rest

private def sumCoeffP3 (a0 b0 c0 : ℕ) : P3 → ℤ
  | [] => 0
  | (k, v) :: rest => (if k == a0 then sumCoeffP2 b0 c0 v else 0) + sumCoeffP3 a0 b0 c0 rest

private noncomputable def deg3 (a b c : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![a, b, c]

private lemma coeff_toMv1 (a0 b0 c0 ka kb : ℕ) (p : P1) :
    MvPolynomial.coeff (deg3 a0 b0 c0) (MvPolynomial.X 0 ^ ka * MvPolynomial.X 1 ^ kb * toMv1 p) =
      if ka = a0 ∧ kb = b0 then sumCoeffP1 c0 p else 0 := by
  induction p with
  | nil => simp [sumCoeffP1, toMv1, toMvGen]
  | cons hd tl ih =>
    rcases hd with ⟨kc, coef⟩
    have hmon : MvPolynomial.X 0 ^ ka * MvPolynomial.X 1 ^ kb * (MvPolynomial.X 2 ^ kc * MvPolynomial.C coef) =
        MvPolynomial.monomial (deg3 ka kb kc) coef := by
      simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_apply, MvPolynomial.monomial_mul,
        mul_one, one_mul, add_zero]
      exact congrArg (fun d => MvPolynomial.monomial d coef)
        (by ext i; fin_cases i <;> simp [deg3])
    have hstep : toMv1 ((kc, coef) :: tl) = MvPolynomial.X 2 ^ kc * MvPolynomial.C coef + toMv1 tl := rfl
    dsimp only [sumCoeffP1]
    rw [hstep, mul_add, MvPolynomial.coeff_add, hmon, MvPolynomial.coeff_monomial, ih]
    have hiff : deg3 ka kb kc = deg3 a0 b0 c0 ↔ (ka = a0 ∧ kb = b0 ∧ kc = c0) := by
      constructor
      · intro h
        exact ⟨by simpa [deg3] using congr_arg (fun f : Fin 3 →₀ ℕ => f 0) h,
               by simpa [deg3] using congr_arg (fun f : Fin 3 →₀ ℕ => f 1) h,
               by simpa [deg3] using congr_arg (fun f : Fin 3 →₀ ℕ => f 2) h⟩
      · rintro ⟨rfl, rfl, rfl⟩; rfl
    simp only [hiff]
    by_cases ha : ka = a0 <;> by_cases hb : kb = b0 <;> by_cases hc : kc = c0 <;>
      simp [ha, hb, hc]

private lemma coeff_toMv2 (a0 b0 c0 ka : ℕ) (p : P2) :
    MvPolynomial.coeff (deg3 a0 b0 c0) (MvPolynomial.X 0 ^ ka * toMv2 p) =
      if ka = a0 then sumCoeffP2 b0 c0 p else 0 := by
  induction p with
  | nil => simp [sumCoeffP2, toMv2, toMvGen]
  | cons hd tl ih =>
    rcases hd with ⟨kb, v⟩
    have hstep : toMv2 ((kb, v) :: tl) = MvPolynomial.X 1 ^ kb * toMv1 v + toMv2 tl := rfl
    dsimp only [sumCoeffP2]
    rw [hstep, mul_add, MvPolynomial.coeff_add, ← mul_assoc, coeff_toMv1, ih]
    by_cases ha : ka = a0 <;> by_cases hb : kb = b0 <;> simp [ha, hb]

private lemma coeff_toMv3 (a0 b0 c0 : ℕ) (p : P3) :
    MvPolynomial.coeff (deg3 a0 b0 c0) (toMv3 p) = sumCoeffP3 a0 b0 c0 p := by
  induction p with
  | nil => simp [sumCoeffP3, toMv3, toMvGen]
  | cons hd tl ih =>
    rcases hd with ⟨ka, v⟩
    have hstep : toMv3 ((ka, v) :: tl) = MvPolynomial.X 0 ^ ka * toMv2 v + toMv3 tl := rfl
    dsimp only [sumCoeffP3]
    rw [hstep, MvPolynomial.coeff_add, coeff_toMv2, ih]
    by_cases ha : ka = a0 <;> simp [ha]

private lemma b_zero : b 0 = 1 := by
  have h0 : sumCoeffP3 0 0 0 oneP3 = 1 := by decide
  have hd : deg3 0 0 0 = Finsupp.equivFunOnFinite.symm fun _ : Fin 3 => 0 := by
    ext i; fin_cases i <;> rfl
  rw [b, pow_zero, ← toMv3_one, ← hd, coeff_toMv3, h0]

private lemma b_one : b 1 = 4 := by
  have h0 : sumCoeffP3 1 1 1 PLit = 4 := by decide
  have hd : deg3 1 1 1 = Finsupp.equivFunOnFinite.symm fun _ : Fin 3 => 1 := by
    ext i; fin_cases i <;> rfl
  rw [b, pow_one, ← toMv3_PLit, ← hd, coeff_toMv3, h0]

private lemma b_two : b 2 = 40 := by
  have h0 : sumCoeffP3 2 2 2 P2Lit = 40 := by decide
  have hd : deg3 2 2 2 = Finsupp.equivFunOnFinite.symm fun _ : Fin 3 => 2 := by
    ext i; fin_cases i <;> rfl
  rw [b, ← toMv3_P2Lit, ← hd, coeff_toMv3, h0]

private lemma recL_b (n : ℕ) (hn : 2 ≤ n) : recL b n = 0 := by
  let m := n - 1
  have hm : 1 ≤ m := by omega
  have hmn : m + 1 = n := by omega
  have hid := congr_arg (fun q => q * P ^ (m - 1)) (toMv_lhs_eq_rhs m)
  have hcoeff := congr_arg (MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin 3 => m + 2)) hid
  have hPpow1 : P ^ 3 * P ^ (m - 1) = P ^ (m + 2) := by rw [← pow_add]; congr 1; omega
  have hPpow2 : P ^ 2 * P ^ (m - 1) = P ^ (m + 1) := by rw [← pow_add]; congr 1; omega
  have hPpow3 : P * P ^ (m - 1) = P ^ m := by
    calc
      P * P ^ (m - 1) = P ^ 1 * P ^ (m - 1) := by rw [pow_one]
      _ = P ^ (1 + (m - 1)) := by rw [← pow_add]
      _ = P ^ m := by congr 1; omega
  have hlhs : MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin 3 => m + 2)
      ((MvPolynomial.C 54 * (MvPolynomial.C ((m + 2 : ℤ) ^ 3) * P ^ 3 -
        MvPolynomial.C ((2 * (m : ℤ) + 3) * (12 * (m : ℤ) ^ 2 + 36 * (m : ℤ) + 28)) *
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun _ : Fin 3 => 1) 1 * P ^ 2 +
        MvPolynomial.C (16 * (m + 1 : ℤ) ^ 3) *
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun _ : Fin 3 => 2) 1 * P)) * P ^ (m - 1)) =
      54 * recL b (m + 1) := by
    have ha1 : (Finsupp.equivFunOnFinite.symm fun _ : Fin 3 => m + 2) =
        (Finsupp.equivFunOnFinite.symm fun _ : Fin 3 => 1) +
        (Finsupp.equivFunOnFinite.symm fun _ : Fin 3 => m + 1) := by
      ext i; simp; omega
    have ha2 : (Finsupp.equivFunOnFinite.symm fun _ : Fin 3 => m + 2) =
        (Finsupp.equivFunOnFinite.symm fun _ : Fin 3 => 2) +
        (Finsupp.equivFunOnFinite.symm fun _ : Fin 3 => m) := by
      ext i; simp; omega
    have hexpand : (MvPolynomial.C 54 * (MvPolynomial.C ((m + 2 : ℤ) ^ 3) * P ^ 3 -
        MvPolynomial.C ((2 * (m : ℤ) + 3) * (12 * (m : ℤ) ^ 2 + 36 * (m : ℤ) + 28)) *
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun _ : Fin 3 => 1) 1 * P ^ 2 +
        MvPolynomial.C (16 * (m + 1 : ℤ) ^ 3) *
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun _ : Fin 3 => 2) 1 * P)) * P ^ (m - 1) =
        MvPolynomial.C 54 * (MvPolynomial.C ((m + 2 : ℤ) ^ 3) * (P ^ 3 * P ^ (m - 1)) -
          MvPolynomial.C ((2 * (m : ℤ) + 3) * (12 * (m : ℤ) ^ 2 + 36 * (m : ℤ) + 28)) *
            (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun _ : Fin 3 => 1) 1 * (P ^ 2 * P ^ (m - 1))) +
          MvPolynomial.C (16 * (m + 1 : ℤ) ^ 3) *
            (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun _ : Fin 3 => 2) 1 * (P * P ^ (m - 1)))) := by
      ring
    rw [hexpand, hPpow1, hPpow2, hPpow3]
    simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_add, MvPolynomial.coeff_sub]
    have hc1 : MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin 3 => m + 2)
        (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun _ : Fin 3 => 1) 1 * P ^ (m + 1)) =
        b (m + 1) := by
      rw [ha1, MvPolynomial.coeff_monomial_mul, one_mul, b]
    have hc2 : MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin 3 => m + 2)
        (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun _ : Fin 3 => 2) 1 * P ^ m) =
        b m := by
      rw [ha2, MvPolynomial.coeff_monomial_mul, one_mul, b]
    rw [hc1, hc2]
    change 54 * ((m + 2 : ℤ) ^ 3 * b (m + 2) -
      (2 * (m : ℤ) + 3) * (12 * (m : ℤ) ^ 2 + 36 * (m : ℤ) + 28) * b (m + 1) +
      16 * (m + 1 : ℤ) ^ 3 * b m) = 54 * recL b (m + 1)
    simp only [recL, Nat.add_sub_cancel]
    push_cast
    ring
  have hrhs : MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin 3 => m + 2)
      ((∑ r : Fin 3,
        ((MvPolynomial.X r * MvPolynomial.pderiv r (U_mv (m : ℤ) r) -
            MvPolynomial.C ((m : ℤ) + 2) * U_mv (m : ℤ) r) * P +
          MvPolynomial.C (m : ℤ) * (MvPolynomial.X r * MvPolynomial.pderiv r P) * U_mv (m : ℤ) r)) * P ^ (m - 1)) = 0 := by
    rw [Finset.sum_mul, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun r _ => ?_
    let U := U_mv (m : ℤ) r
    have hterm : ((MvPolynomial.X r * MvPolynomial.pderiv r U - MvPolynomial.C ((m : ℤ) + 2) * U) * P +
          MvPolynomial.C (m : ℤ) * (MvPolynomial.X r * MvPolynomial.pderiv r P) * U) * P ^ (m - 1) =
        MvPolynomial.X r * MvPolynomial.pderiv r (U * P ^ m) - MvPolynomial.C ((m : ℤ) + 2) * (U * P ^ m) := by
      rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow]
      have hm_nat : (m : MvPolynomial (Fin 3) ℤ) = MvPolynomial.C (m : ℤ) := by simp
      calc
        ((MvPolynomial.X r * MvPolynomial.pderiv r U - MvPolynomial.C ((m : ℤ) + 2) * U) * P +
            MvPolynomial.C (m : ℤ) * (MvPolynomial.X r * MvPolynomial.pderiv r P) * U) * P ^ (m - 1)
          = MvPolynomial.X r * MvPolynomial.pderiv r U * (P * P ^ (m - 1)) +
              MvPolynomial.X r * ((m : MvPolynomial (Fin 3) ℤ) * P ^ (m - 1) * MvPolynomial.pderiv r P) * U -
              MvPolynomial.C ((m : ℤ) + 2) * (U * (P * P ^ (m - 1))) := by
            rw [hm_nat]; ring
        _ = MvPolynomial.X r * (MvPolynomial.pderiv r U * P ^ m +
              U * ((m : MvPolynomial (Fin 3) ℤ) * P ^ (m - 1) * MvPolynomial.pderiv r P)) -
              MvPolynomial.C ((m : ℤ) + 2) * (U * P ^ m) := by
            rw [hPpow3]; ring
    rw [hterm, MvPolynomial.coeff_sub, coeff_X_mul_pderiv, MvPolynomial.coeff_C_mul]
    simp
  rw [hlhs, hrhs] at hcoeff
  have h54 : recL b (m + 1) = 0 := by omega
  rwa [hmn] at h54

private lemma b_eq_a (n : ℕ) : b n = (a n : ℤ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | _ | k
    · simp [b_zero, a_zero]
    · have ha1 : a 1 = 4 := by decide
      simp [b_one, ha1]
    · have ha2 : a 2 = 40 := by decide
      simp [b_two, ha2]
    · have hrb := recL_b (k + 2) (by omega)
      have hra := recL_a (k + 2) (by omega)
      have ih1 := ih (k + 2) (by omega)
      have ih0 := ih (k + 1) (by omega)
      simp only [recL] at hrb hra
      have hcube : ((k + 3 : ℤ) ^ 3) * b (k + 3) = ((k + 3 : ℤ) ^ 3) * (a (k + 3) : ℤ) := by
        calc
          ((k + 3 : ℤ) ^ 3) * b (k + 3)
            = (2 * ((k + 2 : ℕ) : ℤ) + 1) * (12 * ((k + 2 : ℕ) : ℤ) ^ 2 + 12 * ((k + 2 : ℕ) : ℤ) + 4) * b (k + 2) -
                16 * ((k + 2 : ℕ) : ℤ) ^ 3 * b (k + 1) := by
              push_cast at hrb ⊢; linarith
          _ = (2 * ((k + 2 : ℕ) : ℤ) + 1) * (12 * ((k + 2 : ℕ) : ℤ) ^ 2 + 12 * ((k + 2 : ℕ) : ℤ) + 4) * (a (k + 2) : ℤ) -
                16 * ((k + 2 : ℕ) : ℤ) ^ 3 * (a (k + 1) : ℤ) := by
              rw [ih1, ih0]
          _ = ((k + 3 : ℤ) ^ 3) * (a (k + 3) : ℤ) := by
              push_cast at hra ⊢; linarith
      exact mul_left_cancel₀ (by positivity) hcube

end PolyCert

end OEISA290575Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a290575.main := by
  refine ⟨OEISA290575Proof.conjunct1, ?_, ?_⟩
  · intro n
    rw [OEISA290575Proof.macMahon_bridge n]
    congr 1
    exact OEISA290575Proof.b_eq_a n
  · intro n
    exact OEISA290575Proof.b_eq_a n
