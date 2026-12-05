import OMAStatements.S_oeis_a126892
import Mathlib

namespace OMA.P_oeis_a126892

open OMA.S_oeis_a126892

private noncomputable def phi : ℝ := Real.goldenRatio
private noncomputable def psi : ℝ := Real.goldenConj
private noncomputable def C4 : ℝ := 1 / (phi ^ 4 - 1)

private lemma phi_sq : phi ^ 2 = phi + 1 := Real.goldenRatio_sq
private lemma psi_sq : psi ^ 2 = psi + 1 := Real.goldenConj_sq
private lemma phi_pos : 0 < phi := Real.goldenRatio_pos
private lemma one_lt_phi : 1 < phi := Real.one_lt_goldenRatio
private lemma phi_lt_two : phi < 2 := Real.goldenRatio_lt_two
private lemma phi_add_psi : phi + psi = 1 := Real.goldenRatio_add_goldenConj
private lemma phi_mul_psi : phi * psi = -1 := Real.goldenRatio_mul_goldenConj
private lemma psi_eq_neg_inv : psi = -(1 / phi) := by
  have h : phi⁻¹ = -psi := Real.inv_goldenRatio
  rw [one_div, h, neg_neg]

private lemma inv_phi_add_inv_sq : 1 / phi + 1 / phi ^ 2 = 1 := by
  have hp : phi ≠ 0 := phi_pos.ne'
  field_simp
  nlinarith [phi_sq]

private lemma inv_pow_add_succ (m : ℕ) (hm : 1 ≤ m) :
    1 / phi ^ m + 1 / phi ^ (m + 1) = 1 / phi ^ (m - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hp : phi ≠ 0 := phi_pos.ne'
  have h1 := inv_phi_add_inv_sq
  calc
    1 / phi ^ (k + 1) + 1 / phi ^ (k + 1 + 1) = (1 / phi + 1 / phi ^ 2) / phi ^ k := by
      field_simp; ring
    _ = 1 / phi ^ k := by rw [h1, one_div]

private lemma inv_pow_sub_step (m : ℕ) :
    1 / phi ^ m - 1 / phi ^ (m + 2) = 1 / phi ^ (m + 1) := by
  have hp : phi ≠ 0 := phi_pos.ne'
  have h1 : 1 - 1 / phi ^ 2 = 1 / phi := by linarith [inv_phi_add_inv_sq]
  calc
    1 / phi ^ m - 1 / phi ^ (m + 2) = (1 - 1 / phi ^ 2) / phi ^ m := by field_simp; ring
    _ = (1 / phi) / phi ^ m := by rw [h1]
    _ = 1 / phi ^ (m + 1) := by field_simp; ring

private lemma phi4_gt_one : 1 < phi ^ 4 := one_lt_pow₀ one_lt_phi (by norm_num)
private lemma phi4_sub_one_pos : 0 < phi ^ 4 - 1 := sub_pos.mpr phi4_gt_one
private lemma two_phi_sub_one_pos : 0 < 2 * phi - 1 := by linarith [one_lt_phi]

private lemma C4_pos : 0 < C4 := div_pos zero_lt_one phi4_sub_one_pos
private lemma C4_eq_sub : C4 = 1 / phi - 1 / (2 * phi - 1) := by
  have hp : phi ≠ 0 := phi_pos.ne'
  have h2 : 2 * phi - 1 ≠ 0 := two_phi_sub_one_pos.ne'
  have h4 : phi ^ 4 - 1 ≠ 0 := phi4_sub_one_pos.ne'
  have hpow : phi ^ 4 = 3 * phi + 2 := by
    calc
      phi ^ 4 = (phi ^ 2) ^ 2 := by ring
      _ = (phi + 1) ^ 2 := by rw [phi_sq]
      _ = phi ^ 2 + 2 * phi + 1 := by ring
      _ = 3 * phi + 2 := by rw [phi_sq]; ring
  have hA : 1 / phi - 1 / (2 * phi - 1) = (phi - 1) / (phi * (2 * phi - 1)) := by
    rw [div_sub_div _ _ phi_pos.ne' two_phi_sub_one_pos.ne']
    ring_nf
  have hprod : (phi - 1) * (phi ^ 4 - 1) = phi * (2 * phi - 1) := by
    rw [hpow]; nlinarith [phi_sq]
  unfold C4
  rw [hA, eq_comm, div_eq_div_iff (mul_pos phi_pos two_phi_sub_one_pos).ne' h4, one_mul, hprod]

private lemma C4_step (t : ℕ) :
    C4 / phi ^ (4 * t) = 1 / phi ^ (4 * t + 4) + C4 / phi ^ (4 * (t + 1)) := by
  have hp : phi ≠ 0 := phi_pos.ne'
  have h4 : phi ^ 4 - 1 ≠ 0 := phi4_sub_one_pos.ne'
  unfold C4
  have hpow : phi ^ (4 * (t + 1)) = phi ^ (4 * t) * phi ^ 4 := by
    rw [mul_add, mul_one, pow_add]
  have hpow2 : phi ^ (4 * t + 4) = phi ^ (4 * t) * phi ^ 4 := by rw [pow_add]
  rw [hpow, hpow2]
  field_simp
  ring

private lemma inv_phi5_lt_C4 : 1 / phi ^ 5 < C4 := by
  unfold C4
  rw [one_div_lt_one_div (pow_pos phi_pos 5) phi4_sub_one_pos]
  have h2 : phi ^ 2 = phi + 1 := phi_sq
  have h3 : phi ^ 3 = 2 * phi + 1 := by
    calc
      phi ^ 3 = phi ^ 2 * phi := by ring
      _ = (phi + 1) * phi := by rw [h2]
      _ = phi ^ 2 + phi := by ring
      _ = 2 * phi + 1 := by rw [h2]; ring
  have h4 : phi ^ 4 = 3 * phi + 2 := by
    calc
      phi ^ 4 = phi ^ 3 * phi := by ring
      _ = (2 * phi + 1) * phi := by rw [h3]
      _ = 2 * phi ^ 2 + phi := by ring
      _ = 3 * phi + 2 := by rw [h2]; ring
  have h5 : phi ^ 5 = 5 * phi + 3 := by
    calc
      phi ^ 5 = phi ^ 4 * phi := by ring
      _ = (3 * phi + 2) * phi := by rw [h4]
      _ = 3 * phi ^ 2 + 2 * phi := by ring
      _ = 5 * phi + 3 := by rw [h2]; ring
  linarith [one_lt_phi]

private lemma C4_lt_inv_phi3 : C4 < 1 / phi ^ 3 := by
  unfold C4
  rw [one_div_lt_one_div phi4_sub_one_pos (pow_pos phi_pos 3)]
  have h2 : phi ^ 2 = phi + 1 := phi_sq
  have h3 : phi ^ 3 = 2 * phi + 1 := by
    calc
      phi ^ 3 = phi ^ 2 * phi := by ring
      _ = (phi + 1) * phi := by rw [h2]
      _ = phi ^ 2 + phi := by ring
      _ = 2 * phi + 1 := by rw [h2]; ring
  have h4 : phi ^ 4 = 3 * phi + 2 := by
    calc
      phi ^ 4 = phi ^ 3 * phi := by ring
      _ = (2 * phi + 1) * phi := by rw [h3]
      _ = 2 * phi ^ 2 + phi := by ring
      _ = 3 * phi + 2 := by rw [h2]; ring
  linarith [one_lt_phi]

private lemma psi_pow_even {m : ℕ} (hm : Even m) : psi ^ m = 1 / phi ^ m := by
  rw [psi_eq_neg_inv, neg_pow, one_div_pow, hm.neg_one_pow, one_mul]

private lemma psi_pow_odd {m : ℕ} (hm : Odd m) : psi ^ m = -(1 / phi ^ m) := by
  rw [psi_eq_neg_inv, neg_pow, one_div_pow, hm.neg_one_pow, neg_one_mul]

private lemma fib_mul_phi (i : ℕ) :
    (Nat.fib i : ℝ) * phi = (Nat.fib (i + 1) : ℝ) - psi ^ i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    match i with
    | 0 => simp [Nat.fib_zero, Nat.fib_one]
    | 1 =>
      rw [show (1 + 1 : ℕ) = 2 by rfl, Nat.fib_one, Nat.fib_two, Nat.cast_one, one_mul, pow_one]
      linarith [phi_add_psi]
    | i + 2 =>
      have h0 := ih i (by omega)
      have h1 := ih (i + 1) (by omega)
      rw [Nat.fib_add_two, Nat.fib_add_two]
      push_cast
      have hpsi : psi ^ (i + 2) = psi ^ i + psi ^ (i + 1) := by
        calc
          psi ^ (i + 2) = psi ^ i * psi ^ 2 := by ring
          _ = psi ^ i * (psi + 1) := by rw [psi_sq]
          _ = psi ^ i + psi ^ (i + 1) := by ring
      linarith

private def Z (n : ℕ) : Finset ℕ := n.zeckendorf.toFinset

private lemma chain_lt_head : ∀ (a : ℕ) (r : List ℕ),
    (a :: r).IsChain (fun u v => v + 2 ≤ u) → ∀ b ∈ r, b + 2 ≤ a
  | _, [], _, _, hb => by simp at hb
  | a, c :: t, h, b, hb => by
    obtain ⟨hac, hct⟩ := List.isChain_cons_cons.mp h
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hbt
    · exact hac
    · have := chain_lt_head c t hct b hbt
      omega

private lemma chain_zeck_props : ∀ l : List ℕ,
    (l ++ [0]).IsChain (fun u v => v + 2 ≤ u) →
    l.Nodup ∧ ∀ x ∈ l, 2 ≤ x ∧ x + 1 ∉ l
  | [], _ => ⟨List.nodup_nil, fun _ hx => by simp at hx⟩
  | hd :: t, h => by
    have h' : (hd :: (t ++ [0])).IsChain (fun u v => v + 2 ≤ u) := h
    have hlt := chain_lt_head hd (t ++ [0]) h'
    have htail : (t ++ [0]).IsChain (fun u v => v + 2 ≤ u) := (List.isChain_cons.mp h').2
    obtain ⟨hnd, htp⟩ := chain_zeck_props t htail
    have ha2 : 2 ≤ hd := by have := hlt 0 (by simp); omega
    have hant : hd ∉ t := fun hat => by have := hlt hd (List.mem_append_left _ hat); omega
    refine ⟨List.nodup_cons.mpr ⟨hant, hnd⟩, fun x hx => ?_⟩
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hxt
    · refine ⟨ha2, fun hmem => ?_⟩
      simp only [List.mem_cons] at hmem
      rcases hmem with heq | hmem
      · omega
      · have := hlt (x + 1) (List.mem_append_left _ hmem); omega
    · refine ⟨(htp x hxt).1, fun hmem => ?_⟩
      simp only [List.mem_cons] at hmem
      rcases hmem with heq | hmem
      · have := hlt x (List.mem_append_left _ hxt); omega
      · exact (htp x hxt).2 hmem

private lemma zeckendorf_nodup (n : ℕ) : n.zeckendorf.Nodup :=
  (chain_zeck_props n.zeckendorf (Nat.isZeckendorfRep_zeckendorf n)).1

private lemma mem_Z_iff (n i : ℕ) : i ∈ Z n ↔ i ∈ n.zeckendorf := List.mem_toFinset

private lemma Z_prop (n : ℕ) : ∀ x ∈ Z n, 2 ≤ x ∧ x + 1 ∉ Z n := by
  have hp := (chain_zeck_props n.zeckendorf (Nat.isZeckendorfRep_zeckendorf n)).2
  intro x hx
  rw [mem_Z_iff] at hx ⊢
  exact hp x hx

private lemma gap_bound : ∀ k : ℕ, ∀ (S : Finset ℕ) (m : ℕ), 1 ≤ m →
    (∀ x ∈ S, m ≤ x ∧ x + 1 ∉ S) →
    (∀ x ∈ S, x < m + k) →
    (Even m → -(1 / phi ^ m) < ∑ x ∈ S, psi ^ x ∧ ∑ x ∈ S, psi ^ x < 1 / phi ^ (m - 1)) ∧
    (Odd m → -(1 / phi ^ (m - 1)) < ∑ x ∈ S, psi ^ x ∧ ∑ x ∈ S, psi ^ x < 1 / phi ^ m)
  | 0, S, m, _, hS, hk => by
    have hSe : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by
      have := (hS x hx).1; have := hk x hx; omega
    subst hSe
    simp only [Finset.sum_empty]
    refine ⟨fun _ => ⟨neg_lt_zero.mpr (one_div_pos.mpr (pow_pos phi_pos m)),
      one_div_pos.mpr (pow_pos phi_pos (m - 1))⟩,
      fun _ => ⟨neg_lt_zero.mpr (one_div_pos.mpr (pow_pos phi_pos (m - 1))),
      one_div_pos.mpr (pow_pos phi_pos m)⟩⟩
  | k + 1, S, m, hm1, hS, hk => by
    by_cases hmS : m ∈ S
    · have hS' : ∀ x ∈ S.erase m, m + 2 ≤ x ∧ x + 1 ∉ S.erase m := by
        intro x hx
        obtain ⟨hne, hxS⟩ := Finset.mem_erase.mp hx
        refine ⟨?_, fun hx1 => (hS x hxS).2 (Finset.mem_erase.mp hx1).2⟩
        have hxge := (hS x hxS).1
        have hnot := (hS m hmS).2
        by_contra hlt
        have : x = m + 1 := by omega
        subst this
        exact hnot hxS
      have hsum : ∑ x ∈ S, psi ^ x = psi ^ m + ∑ x ∈ S.erase m, psi ^ x := by
        rw [← Finset.add_sum_erase S (fun x => psi ^ x) hmS]
      have hk' : ∃ k' < k + 1, ∀ x ∈ S.erase m, x < (m + 2) + k' := by
        cases k with
        | zero =>
          refine ⟨0, Nat.zero_lt_one, fun x hx => ?_⟩
          exfalso
          have hx1 := (hS' x hx).1
          have hx2 := hk x (Finset.erase_subset _ _ hx)
          omega
        | succ k' =>
          refine ⟨k', by omega, fun x hx => ?_⟩
          have hx2 := hk x (Finset.erase_subset _ _ hx)
          omega
      obtain ⟨k', hk'lt, hk'bound⟩ := hk'
      have ih := gap_bound k' (S.erase m) (m + 2) (by omega) hS' hk'bound
      have hlt_pow : 1 / phi ^ (m + 2) < 1 / phi ^ m :=
        one_div_lt_one_div_of_lt (pow_pos phi_pos m)
          (by rw [pow_add]; exact lt_mul_of_one_lt_right (pow_pos phi_pos m) (one_lt_pow₀ one_lt_phi (by norm_num)))
      have hp0 : 0 < 1 / phi ^ m := one_div_pos.mpr (pow_pos phi_pos m)
      refine ⟨fun hm => ?_, fun hm => ?_⟩
      · have hm2 : Even (m + 2) := hm.add even_two
        obtain ⟨hl, hu⟩ := ih.1 hm2
        rw [hsum, psi_pow_even hm]
        have hu1 : (m + 2) - 1 = m + 1 := by omega
        rw [hu1] at hu
        constructor
        · linarith
        · linarith [inv_pow_add_succ m hm1]
      · have hm2 : Odd (m + 2) := hm.add_even even_two
        obtain ⟨hl, hu⟩ := ih.2 hm2
        rw [hsum, psi_pow_odd hm]
        have hu1 : (m + 2) - 1 = m + 1 := by omega
        rw [hu1] at hl
        constructor
        · linarith [inv_pow_add_succ m hm1]
        · linarith
    · have hS' : ∀ x ∈ S, m + 1 ≤ x ∧ x + 1 ∉ S := fun x hx =>
        ⟨by have hxm := (hS x hx).1; by_contra hlt; have heq : x = m := by omega
            rw [heq] at hx; exact hmS hx,
          (hS x hx).2⟩
      have ih := gap_bound k S (m + 1) (by omega) hS' (fun x hx => by have := hk x hx; omega)
      have hlt_pow : 1 / phi ^ (m + 1) < 1 / phi ^ (m - 1) :=
        one_div_lt_one_div_of_lt (pow_pos phi_pos (m - 1)) (by
          have : m + 1 = (m - 1) + 2 := by omega
          rw [this, pow_add]
          exact lt_mul_of_one_lt_right (pow_pos phi_pos _) (one_lt_pow₀ one_lt_phi (by norm_num)))
      refine ⟨fun hm => ?_, fun hm => ?_⟩
      · obtain ⟨hl, hu⟩ := ih.2 (hm.add_one)
        rw [Nat.add_sub_cancel] at hl
        exact ⟨hl, hu.trans hlt_pow⟩
      · obtain ⟨hl, hu⟩ := ih.1 (Odd.add_one hm)
        rw [Nat.add_sub_cancel] at hu
        exact ⟨(neg_lt_neg_iff.mpr hlt_pow).trans hl, hu⟩
termination_by k => k

private def S_next (n : ℕ) : ℕ := ∑ i ∈ Z n, Nat.fib (i + 1)
private def M_val (n : ℕ) : ℕ := S_next n + 1
private noncomputable def E_val (n : ℕ) : ℝ := ∑ i ∈ Z n, psi ^ i
private noncomputable def alpha (n : ℕ) : ℝ := 1 / phi - E_val n

private lemma S_next_mul (n : ℕ) :
    (n : ℝ) * phi = (S_next n : ℝ) - E_val n := by
  have hsum : n = ∑ i ∈ Z n, Nat.fib i := by
    have h1 := Nat.sum_zeckendorf_fib n
    rw [← List.sum_toFinset _ (zeckendorf_nodup n)] at h1
    exact h1.symm
  conv_lhs => rw [hsum]
  push_cast
  rw [Finset.sum_mul]
  simp_rw [fib_mul_phi]
  rw [Finset.sum_sub_distrib]
  unfold S_next E_val
  push_cast
  rfl

private lemma succ_mul_phi (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * phi = (M_val n : ℝ) + alpha n := by
  have hp := S_next_mul n
  have h1 : phi = 1 + 1 / phi := by linarith [phi_add_psi, psi_eq_neg_inv]
  push_cast [M_val]
  unfold alpha
  linarith

private lemma alpha_bounds (n : ℕ) : 0 < alpha n ∧ alpha n < 1 := by
  let N := (Z n).sup id + 1
  have hN : ∀ x ∈ Z n, x < 2 + N := fun x hx =>
    by have := Finset.le_sup (f := id) hx; change x ≤ (Z n).sup id at this; omega
  have hgb := (gap_bound N (Z n) 2 (by norm_num) (Z_prop n) hN).1 even_two
  simp only [Nat.reduceSub] at hgb
  rw [pow_one] at hgb
  unfold alpha E_val
  constructor <;> linarith [inv_phi_add_inv_sq]

private lemma floor_succ_phi (n : ℕ) :
    ⌊((n + 1 : ℕ) : ℝ) * phi⌋₊ = M_val n := by
  refine (Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg _) phi_pos.le)).mpr ?_
  have ⟨ha0, ha1⟩ := alpha_bounds n
  have h := succ_mul_phi n
  push_cast at h ⊢
  constructor <;> linarith

private lemma n_succ_le_M_val (n : ℕ) : n + 1 ≤ M_val n := by
  have hsum : n = ∑ i ∈ Z n, Nat.fib i := by
    have h1 := Nat.sum_zeckendorf_fib n
    rw [← List.sum_toFinset _ (zeckendorf_nodup n)] at h1
    exact h1.symm
  have hle : ∑ i ∈ Z n, Nat.fib i ≤ ∑ i ∈ Z n, Nat.fib (i + 1) :=
    Finset.sum_le_sum fun i _ => Nat.fib_mono (Nat.le_succ i)
  unfold M_val S_next
  omega

private lemma alpha_lt_inv_phi2_of_mem (n : ℕ) (h2 : 2 ∈ n.zeckendorf) :
    alpha n < 1 / phi ^ 2 := by
  rw [← mem_Z_iff] at h2
  have hE : E_val n = psi ^ 2 + ∑ x ∈ (Z n).erase 2, psi ^ x := by
    unfold E_val
    rw [← Finset.add_sum_erase (Z n) (fun x => psi ^ x) h2]
  have hS' : ∀ x ∈ (Z n).erase 2, 4 ≤ x ∧ x + 1 ∉ (Z n).erase 2 := by
    intro x hx
    obtain ⟨hne, hxZ⟩ := Finset.mem_erase.mp hx
    have h2n := (Z_prop n 2 h2).2
    have hxZ' := Z_prop n x hxZ
    refine ⟨?_, fun hx1 => hxZ'.2 (Finset.mem_erase.mp hx1).2⟩
    by_contra hlt
    have : x = 3 := by omega
    subst this
    exact h2n hxZ
  let N := ((Z n).erase 2).sup id + 1
  have hN : ∀ x ∈ (Z n).erase 2, x < 4 + N := fun x hx =>
    by have := Finset.le_sup (f := id) hx; change x ≤ ((Z n).erase 2).sup id at this; omega
  have hgb := (gap_bound N ((Z n).erase 2) 4 (by norm_num) hS' hN).1 (by decide)
  have h1 := inv_pow_sub_step 2
  have h2' := inv_pow_add_succ 2 (by norm_num)
  simp only [Nat.reduceAdd, Nat.reduceSub, pow_one] at hgb h1 h2'
  unfold alpha
  rw [hE, psi_pow_even even_two]
  linarith [inv_phi_add_inv_sq]

private lemma inv_phi2_lt_alpha_of_notMem (n : ℕ) (h2 : 2 ∉ n.zeckendorf) :
    1 / phi ^ 2 < alpha n := by
  rw [← mem_Z_iff] at h2
  have hS' : ∀ x ∈ Z n, 3 ≤ x ∧ x + 1 ∉ Z n := fun x hx =>
    ⟨by have hxm := (Z_prop n x hx).1; by_contra hlt; have heq : x = 2 := by omega
        rw [heq] at hx; exact h2 hx,
      (Z_prop n x hx).2⟩
  let N := (Z n).sup id + 1
  have hN : ∀ x ∈ Z n, x < 3 + N := fun x hx =>
    by have := Finset.le_sup (f := id) hx; change x ≤ (Z n).sup id at this; omega
  have hgb := (gap_bound N (Z n) 3 (by norm_num) hS' hN).2 (by decide)
  have h1 := inv_pow_add_succ 2 (by norm_num)
  simp only [Nat.reduceAdd, Nat.reduceSub, pow_one] at hgb h1
  unfold alpha E_val
  linarith [inv_phi_add_inv_sq]

private def EndsInFrom (S : Finset ℕ) (t k : ℕ) : Prop :=
  ∀ i : ℕ, 4 * t + 3 ≤ i → i < 4 * (t + k) + 3 →
    (i ∈ S ↔ (∃ r : ℕ, t + 1 ≤ r ∧ r ≤ t + k ∧ i = 4 * r) ∨ i = 4 * (t + k) + 2)

private lemma block4_iff : ∀ k : ℕ, ∀ (t : ℕ) (S : Finset ℕ),
    (∀ x ∈ S, 4 * t + 3 ≤ x ∧ x + 1 ∉ S) →
    (∀ x ∈ S, x < 4 * t + 3 + k) →
    ((C4 / phi ^ (4 * t) < ∑ x ∈ S, psi ^ x ↔ ∃ m : ℕ, 1 ≤ m ∧ EndsInFrom S t m) ∧
      ∑ x ∈ S, psi ^ x ≠ C4 / phi ^ (4 * t))
  | k, t, S, hS, hk => by
    have hCpos : 0 < C4 / phi ^ (4 * t) := div_pos C4_pos (pow_pos phi_pos _)
    by_cases h4 : 4 * t + 4 ∈ S
    · have h3 : 4 * t + 3 ∉ S := fun h => (hS (4 * t + 3) h).2 h4
      have h5 : 4 * t + 5 ∉ S := (hS (4 * t + 4) h4).2
      by_cases h6 : 4 * t + 6 ∈ S
      · have h7 : 4 * t + 7 ∉ S := (hS (4 * t + 6) h6).2
        have hm1 : ∃ m : ℕ, 1 ≤ m ∧ EndsInFrom S t m := by
          refine ⟨1, le_rfl, fun i hi1 hi2 => ?_⟩
          have : i = 4 * t + 3 ∨ i = 4 * t + 4 ∨ i = 4 * t + 5 ∨ i = 4 * t + 6 := by omega
          rcases this with rfl | rfl | rfl | rfl
          · exact ⟨fun h => absurd h h3, fun h => by rcases h with ⟨r, _, _, _⟩ | _ <;> omega⟩
          · exact ⟨fun _ => Or.inl ⟨t + 1, by omega, by omega, by omega⟩, fun _ => h4⟩
          · exact ⟨fun h => absurd h h5, fun h => by rcases h with ⟨r, _, _, _⟩ | _ <;> omega⟩
          · exact ⟨fun _ => Or.inr (by omega), fun _ => h6⟩
        let S' := (S.erase (4 * t + 4)).erase (4 * t + 6)
        have hsum : ∑ x ∈ S, psi ^ x = psi ^ (4 * t + 4) + psi ^ (4 * t + 6) + ∑ x ∈ S', psi ^ x := by
          have h6S' : 4 * t + 6 ∈ S.erase (4 * t + 4) := Finset.mem_erase.mpr ⟨by omega, h6⟩
          rw [← Finset.add_sum_erase S (fun x => psi ^ x) h4]
          rw [← Finset.add_sum_erase (S.erase (4 * t + 4)) (fun x => psi ^ x) h6S']
          ring
        have hS' : ∀ x ∈ S', 4 * t + 8 ≤ x ∧ x + 1 ∉ S' := by
          intro x hx
          obtain ⟨hne6, hx6⟩ := Finset.mem_erase.mp hx
          obtain ⟨hne4, hxS⟩ := Finset.mem_erase.mp hx6
          have hxge := (hS x hxS).1
          refine ⟨?_, fun hx1 => (hS x hxS).2 (Finset.mem_erase.mp (Finset.mem_erase.mp hx1).2).2⟩
          by_contra hlt
          have : x = 4 * t + 3 ∨ x = 4 * t + 5 ∨ x = 4 * t + 7 := by omega
          rcases this with rfl | rfl | rfl
          · exact h3 hxS
          · exact h5 hxS
          · exact h7 hxS
        have hgb := (gap_bound k S' (4 * t + 8) (by omega) hS' (fun x hx => by
          have := hk x (Finset.erase_subset _ _ (Finset.erase_subset _ _ hx)); omega)).1
          (⟨2 * t + 4, by ring⟩)
        have hstep : C4 / phi ^ (4 * t) < ∑ x ∈ S, psi ^ x := by
          rw [hsum, psi_pow_even ⟨2 * t + 2, by ring⟩, psi_pow_even ⟨2 * t + 3, by ring⟩]
          have hsub : 1 / phi ^ (4 * t + 6) - 1 / phi ^ (4 * t + 8) = 1 / phi ^ (4 * t + 7) :=
            inv_pow_sub_step (4 * t + 6)
          have hC : C4 / phi ^ (4 * (t + 1)) < 1 / phi ^ (4 * t + 7) := by
            have hpow : phi ^ (4 * (t + 1)) = phi ^ (4 * t + 4) := by ring_nf
            have hpow7 : phi ^ (4 * t + 7) = phi ^ (4 * t + 4) * phi ^ 3 := by ring
            rw [hpow, hpow7]
            have hp4 : 0 < 1 / phi ^ (4 * t + 4) := one_div_pos.mpr (pow_pos phi_pos _)
            calc
              C4 / phi ^ (4 * t + 4) = C4 * (1 / phi ^ (4 * t + 4)) := by ring
              _ < (1 / phi ^ 3) * (1 / phi ^ (4 * t + 4)) := mul_lt_mul_of_pos_right C4_lt_inv_phi3 hp4
              _ = 1 / (phi ^ (4 * t + 4) * phi ^ 3) := by ring
          have hcs := C4_step t
          linarith
        exact ⟨⟨fun _ => hm1, fun _ => hstep⟩, hstep.ne'⟩
      · let S' := S.erase (4 * t + 4)
        have hk4 : 4 * t + 4 < 4 * t + 3 + k := hk (4 * t + 4) h4
        have hS' : ∀ x ∈ S', 4 * (t + 1) + 3 ≤ x ∧ x + 1 ∉ S' := by
          intro x hx
          obtain ⟨hne4, hxS⟩ := Finset.mem_erase.mp hx
          have hxge := (hS x hxS).1
          refine ⟨?_, fun hx1 => (hS x hxS).2 (Finset.mem_erase.mp hx1).2⟩
          by_contra hlt
          have : x = 4 * t + 3 ∨ x = 4 * t + 5 ∨ x = 4 * t + 6 := by omega
          rcases this with rfl | rfl | rfl
          · exact h3 hxS
          · exact h5 hxS
          · exact h6 hxS
        have hsum : ∑ x ∈ S, psi ^ x = 1 / phi ^ (4 * t + 4) + ∑ x ∈ S', psi ^ x := by
          rw [← Finset.add_sum_erase S (fun x => psi ^ x) h4, psi_pow_even ⟨2 * t + 2, by ring⟩]
        have hEnd_one : ¬ EndsInFrom S t 1 :=
          fun h => h6 ((h (4 * t + 6) (by omega) (by omega)).mpr (Or.inr (by omega)))
        have hEnd_shift : ∀ m : ℕ, 1 ≤ m → (EndsInFrom S t (m + 1) ↔ EndsInFrom S' (t + 1) m) := by
          intro m hm
          constructor
          · intro h i hi1 hi2
            have hi4 : i ≠ 4 * t + 4 := by omega
            have h1 := h i (by omega) (by omega)
            rw [Finset.mem_erase, and_iff_right hi4]
            refine h1.trans ⟨fun hr => ?_, fun hr => ?_⟩
            · rcases hr with ⟨r, hr1, hr2, rfl⟩ | rfl
              · exact Or.inl ⟨r, by omega, by omega, rfl⟩
              · exact Or.inr (by omega)
            · rcases hr with ⟨r, hr1, hr2, rfl⟩ | rfl
              · exact Or.inl ⟨r, by omega, by omega, rfl⟩
              · exact Or.inr (by omega)
          · intro h i hi1 hi2
            by_cases hi7 : i < 4 * (t + 1) + 3
            · have hi_cases : i = 4 * t + 3 ∨ i = 4 * t + 4 ∨ i = 4 * t + 5 ∨ i = 4 * t + 6 := by omega
              rcases hi_cases with rfl | rfl | rfl | rfl
              · exact ⟨fun hc => absurd hc h3, fun hr => by rcases hr with ⟨r, _, _, _⟩ | _ <;> omega⟩
              · exact ⟨fun _ => Or.inl ⟨t + 1, by omega, by omega, by omega⟩, fun _ => h4⟩
              · exact ⟨fun hc => absurd hc h5, fun hr => by rcases hr with ⟨r, _, _, _⟩ | _ <;> omega⟩
              · exact ⟨fun hc => absurd hc h6, fun hr => by rcases hr with ⟨r, _, _, _⟩ | _ <;> omega⟩
            · have hi4 : i ≠ 4 * t + 4 := by omega
              have h1 := h i (by omega) (by omega)
              rw [Finset.mem_erase, and_iff_right hi4] at h1
              refine h1.trans ⟨fun hr => ?_, fun hr => ?_⟩
              · rcases hr with ⟨r, hr1, hr2, rfl⟩ | rfl
                · exact Or.inl ⟨r, by omega, by omega, rfl⟩
                · exact Or.inr (by omega)
              · rcases hr with ⟨r, hr1, hr2, rfl⟩ | rfl
                · exact Or.inl ⟨r, by omega, by omega, rfl⟩
                · exact Or.inr (by omega)
        have hEnd_equiv : (∃ m : ℕ, 1 ≤ m ∧ EndsInFrom S t m) ↔
            (∃ m : ℕ, 1 ≤ m ∧ EndsInFrom S' (t + 1) m) := by
          constructor
          · rintro ⟨m, hm1, hm⟩
            match m with
            | 0 => omega
            | 1 => exact absurd hm hEnd_one
            | m + 2 => exact ⟨m + 1, by omega, (hEnd_shift (m + 1) (by omega)).mp hm⟩
          · rintro ⟨m, hm1, hm⟩
            exact ⟨m + 1, by omega, (hEnd_shift m hm1).mpr hm⟩
        have ih_sub : ∃ r < k, ∀ x ∈ S', x < 4 * (t + 1) + 3 + r := by
          by_cases hk4le : 4 ≤ k
          · refine ⟨k - 4, by omega, fun x hx => ?_⟩
            have := hk x (Finset.erase_subset _ _ hx); omega
          · refine ⟨0, by omega, fun x hx => ?_⟩
            exfalso
            have hx1 := (hS' x hx).1
            have hx2 := hk x (Finset.erase_subset _ _ hx)
            omega
        obtain ⟨r, hr_lt, hr_bound⟩ := ih_sub
        have ih := block4_iff r (t + 1) S' hS' hr_bound
        have hcs := C4_step t
        rw [hsum, hcs, add_lt_add_iff_left, ne_eq, add_right_inj]
        exact ⟨ih.1.trans hEnd_equiv.symm, ih.2⟩
    · have hno : ¬ ∃ m : ℕ, 1 ≤ m ∧ EndsInFrom S t m := by
        rintro ⟨m, hm1, hm⟩
        exact h4 ((hm (4 * t + 4) (by omega) (by omega)).mpr (Or.inl ⟨t + 1, by omega, by omega, by omega⟩))
      have hlt : ∑ x ∈ S, psi ^ x < C4 / phi ^ (4 * t) := by
        by_cases h3 : 4 * t + 3 ∈ S
        · let S' := S.erase (4 * t + 3)
          have hS' : ∀ x ∈ S', 4 * t + 5 ≤ x ∧ x + 1 ∉ S' := by
            intro x hx
            obtain ⟨hne3, hxS⟩ := Finset.mem_erase.mp hx
            have hxge := (hS x hxS).1
            refine ⟨?_, fun hx1 => (hS x hxS).2 (Finset.mem_erase.mp hx1).2⟩
            by_contra hlt
            have : x = 4 * t + 4 := by omega
            subst this
            exact h4 hxS
          have hgb := (gap_bound k S' (4 * t + 5) (by omega) hS' (fun x hx => by
            have := hk x (Finset.erase_subset _ _ hx); omega)).2 ⟨2 * t + 2, by ring⟩
          have hsum : ∑ x ∈ S, psi ^ x = psi ^ (4 * t + 3) + ∑ x ∈ S', psi ^ x := by
            rw [← Finset.add_sum_erase S (fun x => psi ^ x) h3]
          rw [hsum, psi_pow_odd ⟨2 * t + 1, by ring⟩]
          have hltp : 1 / phi ^ (4 * t + 5) < 1 / phi ^ (4 * t + 3) := by
            refine one_div_lt_one_div_of_lt (pow_pos phi_pos _) ?_
            calc
              phi ^ (4 * t + 3) = phi ^ (4 * t + 3) * 1 := (mul_one _).symm
              _ < phi ^ (4 * t + 3) * phi ^ 2 :=
                mul_lt_mul_of_pos_left (one_lt_pow₀ one_lt_phi (by norm_num)) (pow_pos phi_pos _)
              _ = phi ^ (4 * t + 5) := by ring
          linarith
        · have hS' : ∀ x ∈ S, 4 * t + 5 ≤ x ∧ x + 1 ∉ S := by
            intro x hx
            have hxge := (hS x hx).1
            refine ⟨?_, (hS x hx).2⟩
            by_contra hlt
            have : x = 4 * t + 3 ∨ x = 4 * t + 4 := by omega
            rcases this with rfl | rfl
            · exact h3 hx
            · exact h4 hx
          have hgb := (gap_bound k S (4 * t + 5) (by omega) hS' (fun x hx => by
            have := hk x hx; omega)).2 ⟨2 * t + 2, by ring⟩
          have h5C : 1 / phi ^ (4 * t + 5) < C4 / phi ^ (4 * t) := by
            have hpow : phi ^ (4 * t + 5) = phi ^ (4 * t) * phi ^ 5 := by ring
            rw [hpow]
            have hp0 : 0 < 1 / phi ^ (4 * t) := one_div_pos.mpr (pow_pos phi_pos _)
            calc
              1 / (phi ^ (4 * t) * phi ^ 5) = (1 / phi ^ 5) * (1 / phi ^ (4 * t)) := by ring
              _ < C4 * (1 / phi ^ (4 * t)) := mul_lt_mul_of_pos_right inv_phi5_lt_C4 hp0
              _ = C4 / phi ^ (4 * t) := by ring
          linarith
      exact ⟨⟨fun hc => absurd hc hlt.not_gt, fun hm => absurd hm hno⟩, hlt.ne⟩
termination_by k => k

private lemma alpha_lt_thresh_iff (n : ℕ) (h2 : 2 ∉ n.zeckendorf) :
    (alpha n < 1 / (2 * phi - 1) ↔ ∃ k : ℕ, 1 ≤ k ∧ EndsIn n k) ∧
    alpha n ≠ 1 / (2 * phi - 1) := by
  have hS : ∀ x ∈ Z n, 3 ≤ x ∧ x + 1 ∉ Z n := by
    intro x hx
    rw [mem_Z_iff] at hx
    have hZ := Z_prop n x ((mem_Z_iff n x).mpr hx)
    refine ⟨?_, hZ.2⟩
    by_contra hlt
    have : x = 2 := by omega
    subst this
    exact h2 hx
  let K := (Z n).sup id + 1
  have hK : ∀ x ∈ Z n, x < 3 + K := fun x hx =>
    by have := Finset.le_sup (f := id) hx; change x ≤ (Z n).sup id at this; omega
  have hb := block4_iff K 0 (Z n) (by simpa using hS) (by simpa using hK)
  simp only [mul_zero, pow_zero, div_one] at hb
  have hal : (alpha n < 1 / (2 * phi - 1) ↔ C4 < E_val n) ∧ E_val n ≠ C4 := by
    have hC := C4_eq_sub
    unfold alpha E_val
    constructor
    · rw [hC]; constructor <;> intro h <;> linarith
    · intro h; apply hb.2; exact h
  have hEnd : (∃ k : ℕ, 1 ≤ k ∧ EndsInFrom (Z n) 0 k) ↔ ∃ k : ℕ, 1 ≤ k ∧ EndsIn n k := by
    constructor <;> rintro ⟨k, hk, h⟩
    · refine ⟨k, hk, fun i hi => ?_⟩
      by_cases hi3 : i < 3
      · constructor
        · intro him
          have := (hS i ((mem_Z_iff n i).mpr him)).1
          omega
        · intro hr
          rcases hr with ⟨r, hr1, _, rfl⟩ | rfl <;> omega
      · rw [← mem_Z_iff]
        simpa using h i (by omega) (by omega)
    · refine ⟨k, hk, fun i _ hi3 => ?_⟩
      rw [mem_Z_iff]
      simpa using h i (by omega)
  refine ⟨hal.1.trans (hb.1.trans hEnd), ?_⟩
  intro heq
  apply hal.2
  unfold alpha at heq
  linarith [C4_eq_sub]

private lemma M_val_succ_cases (n : ℕ) :
    (2 ∈ n.zeckendorf → M_val (n + 1) = M_val n + 1 ∧
      alpha (n + 1) = alpha n + 1 / phi) ∧
    (2 ∉ n.zeckendorf → M_val (n + 1) = M_val n + 2 ∧
      alpha (n + 1) = alpha n - 1 / phi ^ 2) := by
  have heq : ((n + 2 : ℕ) : ℝ) * phi = ((M_val n + 1 : ℕ) : ℝ) + (alpha n + 1 / phi) := by
    have h1 := succ_mul_phi n
    have hphi : phi = 1 + 1 / phi := by linarith [phi_add_psi, psi_eq_neg_inv]
    push_cast at h1 ⊢
    linarith
  have hfloor : ∀ k : ℕ, ∀ r : ℝ, ((n + 2 : ℕ) : ℝ) * phi = (k : ℝ) + r → 0 ≤ r → r < 1 →
      M_val (n + 1) = k ∧ alpha (n + 1) = r := by
    intro k r hkr hr0 hr1
    have hfl : M_val (n + 1) = k := by
      rw [← floor_succ_phi (n + 1), Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg _) phi_pos.le)]
      push_cast at hkr ⊢; constructor <;> linarith
    refine ⟨hfl, ?_⟩
    have h2 := succ_mul_phi (n + 1)
    rw [hfl] at h2
    push_cast at h2 hkr
    linarith
  refine ⟨fun h2 => ?_, fun h2 => ?_⟩
  · have ha0 := (alpha_bounds n).1
    have ha2 := alpha_lt_inv_phi2_of_mem n h2
    refine hfloor (M_val n + 1) (alpha n + 1 / phi) heq (by linarith [one_div_pos.mpr phi_pos]) ?_
    linarith [inv_phi_add_inv_sq]
  · have ha1 := (alpha_bounds n).2
    have ha2 := inv_phi2_lt_alpha_of_notMem n h2
    have heq2 : ((n + 2 : ℕ) : ℝ) * phi = ((M_val n + 2 : ℕ) : ℝ) + (alpha n - 1 / phi ^ 2) := by
      push_cast at heq ⊢; linarith [inv_phi_add_inv_sq]
    refine hfloor (M_val n + 2) (alpha n - 1 / phi ^ 2) heq2 (by linarith) ?_
    have hp2 : 0 < 1 / phi ^ 2 := one_div_pos.mpr (pow_pos phi_pos 2)
    linarith

private def G (n : ℕ) : ℕ := M_val n - (n + 1)

private lemma G_add_one_add_G_G (n : ℕ) : G (n + 1) + G (G n) = n + 1 := by
  have hnM := n_succ_le_M_val n
  have hGnM := n_succ_le_M_val (G n)
  have h1 := succ_mul_phi n
  have h2 := succ_mul_phi (G n)
  have hG_cast : (M_val n : ℝ) = ((n + 1 : ℕ) : ℝ) + (G n : ℝ) := by
    unfold G; push_cast [hnM]; ring
  have hn_phi : ((n + 1 : ℕ) : ℝ) = ((G n : ℝ) + alpha n) * phi := by
    have hp := h1
    rw [hG_cast] at hp
    have : ((n + 1 : ℕ) : ℝ) * (phi - 1) = (G n : ℝ) + alpha n := by linarith
    calc
      ((n + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) * (phi ^ 2 - phi) := by nlinarith [phi_sq]
      _ = ((n + 1 : ℕ) : ℝ) * (phi - 1) * phi := by ring
      _ = ((G n : ℝ) + alpha n) * phi := by rw [this]
  have hrel : (M_val (G n) : ℝ) - ((n + 1 : ℕ) : ℝ) = (1 - alpha n) * phi - alpha (G n) := by
    push_cast at h2 hn_phi ⊢; linarith
  have ha0 := (alpha_bounds n).1
  have ha1 := (alpha_bounds n).2
  have hb0 := (alpha_bounds (G n)).1
  have hb1 := (alpha_bounds (G n)).2
  by_cases h2 : 2 ∈ n.zeckendorf
  · have hM := (M_val_succ_cases n).1 h2
    have ha2 := alpha_lt_inv_phi2_of_mem n h2
    have hgt : (0 : ℝ) < (1 - alpha n) * phi - alpha (G n) := by
      have hp1 : 1 < (1 - alpha n) * phi := by
        have hinv : 1 / phi ^ 2 = 1 - 1 / phi := by linarith [inv_phi_add_inv_sq]
        have hlt : 1 / phi < 1 - alpha n := by linarith
        have := mul_lt_mul_of_pos_right hlt phi_pos
        have hp : (1 / phi) * phi = 1 := one_div_mul_cancel phi_pos.ne'
        linarith
      linarith
    have hlt2 : (1 - alpha n) * phi - alpha (G n) < 2 := by nlinarith [phi_lt_two]
    have hMG : (M_val (G n) : ℤ) - (n + 1 : ℤ) = 1 := by
      push_cast at hrel
      have hreal : ((M_val (G n) : ℤ) - (n + 1 : ℤ) : ℝ) = (1 - alpha n) * phi - alpha (G n) := by
        push_cast; exact hrel
      have h0' : (0 : ℤ) < (M_val (G n) : ℤ) - (n + 1 : ℤ) := by exact_mod_cast (hreal ▸ hgt)
      have h2' : (M_val (G n) : ℤ) - (n + 1 : ℤ) < 2 := by exact_mod_cast (hreal ▸ hlt2)
      omega
    have hMG_nat : M_val (G n) = n + 2 := by omega
    have hle : G n + 1 ≤ n + 2 := hMG_nat ▸ hGnM
    have hG1 : G (n + 1) = G n := by unfold G; rw [hM.1]; omega
    rw [hG1]
    change G n + (M_val (G n) - (G n + 1)) = n + 1
    rw [hMG_nat]
    omega
  · have hM := (M_val_succ_cases n).2 h2
    have ha2 := inv_phi2_lt_alpha_of_notMem n h2
    have hlt1 : (1 - alpha n) * phi - alpha (G n) < 1 := by
      have hinv : 1 / phi ^ 2 = 1 - 1 / phi := by linarith [inv_phi_add_inv_sq]
      have hlt : 1 - alpha n < 1 / phi := by linarith
      have := mul_lt_mul_of_pos_right hlt phi_pos
      have hp : (1 / phi) * phi = 1 := one_div_mul_cancel phi_pos.ne'
      linarith
    have hgtneg : (-1 : ℝ) < (1 - alpha n) * phi - alpha (G n) := by
      have : 0 ≤ (1 - alpha n) * phi := mul_nonneg (by linarith) phi_pos.le
      linarith
    have hMG : (M_val (G n) : ℤ) - (n + 1 : ℤ) = 0 := by
      push_cast at hrel
      have hreal : ((M_val (G n) : ℤ) - (n + 1 : ℤ) : ℝ) = (1 - alpha n) * phi - alpha (G n) := by
        push_cast; exact hrel
      have h0' : (-1 : ℤ) < (M_val (G n) : ℤ) - (n + 1 : ℤ) := by exact_mod_cast (hreal ▸ hgtneg)
      have h1' : (M_val (G n) : ℤ) - (n + 1 : ℤ) < 1 := by exact_mod_cast (hreal ▸ hlt1)
      omega
    have hMG_nat : M_val (G n) = n + 1 := by omega
    have hle : G n + 1 ≤ n + 1 := hMG_nat ▸ hGnM
    have hG1 : G (n + 1) = G n + 1 := by unfold G; rw [hM.1]; omega
    rw [hG1]
    change G n + 1 + (M_val (G n) - (G n + 1)) = n + 1
    rw [hMG_nat]
    omega

private lemma G_le_self (n : ℕ) : G n ≤ n := by
  induction n with
  | zero => unfold G M_val S_next Z; simp
  | succ n _ => have := G_add_one_add_G_G n; omega

private lemma H_eq_G (H : ℕ → ℕ) (h0 : H 0 = 0)
    (hrec : ∀ n : ℕ, H (n + 1) = n + 1 - H (H n)) (n : ℕ) : H n = G n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => rw [h0]; unfold G M_val S_next Z; simp
    | n + 1 =>
      have hHn : H n = G n := ih n (by omega)
      have hGn : G n ≤ n := G_le_self n
      have hHHn : H (H n) = G (G n) := by rw [hHn]; exact ih (G n) (by omega)
      rw [hrec n, hHHn]
      have := G_add_one_add_G_G n
      omega

private lemma G_in_Z2 (n : ℕ) (h2 : 2 ∈ n.zeckendorf) :
    G (n - G n) = 2 * G n - n - 1 ∧ n + 1 ≤ 2 * G n := by
  have hnM := n_succ_le_M_val n
  have hGn := G_le_self n
  have hM := (M_val_succ_cases n).1 h2
  have hstep := G_add_one_add_G_G n
  have hGnM := n_succ_le_M_val (G n)
  have hMG : M_val (G n) = n + 2 := by
    have hG1 : G (n + 1) = G n := by unfold G; omega
    unfold G at hstep hGnM hG1 ⊢
    omega
  have ha := succ_mul_phi n
  have hG_cast : (M_val n : ℝ) = ((n + 1 : ℕ) : ℝ) + (G n : ℝ) := by
    unfold G; push_cast [hnM]; ring
  have haG := succ_mul_phi (G n)
  rw [hMG] at haG
  have h_beta : alpha (G n) = phi - 1 - alpha n * phi := by
    push_cast at ha haG hG_cast
    have hn_phi : (G n : ℝ) * phi = (n + 1 : ℝ) - alpha n * phi := by nlinarith [phi_sq]
    linarith
  have htarget : ((n - G n + 1 : ℕ) : ℝ) * phi = (G n : ℝ) + alpha n * phi ^ 2 := by
    have hsub : ((n - G n + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) - (G n : ℝ) := by
      push_cast [hGn]; ring
    rw [hsub]
    push_cast at ha haG hG_cast ⊢
    nlinarith [phi_sq]
  have ha0 := (alpha_bounds n).1
  have ha2 := alpha_lt_inv_phi2_of_mem n h2
  have hapos : 0 < alpha n * phi ^ 2 := mul_pos ha0 (pow_pos phi_pos 2)
  have halt1 : alpha n * phi ^ 2 < 1 := by
    have hp : (1 / phi ^ 2) * phi ^ 2 = 1 := one_div_mul_cancel (pow_ne_zero 2 phi_pos.ne')
    have hmul := mul_lt_mul_of_pos_right ha2 (pow_pos phi_pos 2)
    linarith
  have hM_sub : M_val (n - G n) = G n := by
    rw [← floor_succ_phi (n - G n), Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg _) phi_pos.le)]
    push_cast at htarget ⊢; constructor <;> linarith
  have hn_le : n - G n + 1 ≤ G n := by
    have := n_succ_le_M_val (n - G n)
    omega
  refine ⟨?_, by omega⟩
  change M_val (n - G n) - (n - G n + 1) = 2 * G n - n - 1
  rw [hM_sub]
  omega

private lemma G_in_not_Z2 (n : ℕ) (h2 : 2 ∉ n.zeckendorf) :
    G n + G (G n) = n := by
  have hstep := G_add_one_add_G_G n
  have hM := (M_val_succ_cases n).2 h2
  have hnM := n_succ_le_M_val n
  have hG1 : G (n + 1) = G n + 1 := by unfold G; omega
  omega

private lemma T_pair_step (v k : ℕ) :
    T v (k + 2) = T v k + T v (k + 1) := by
  have h3 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
  have h4 : Nat.fib (k + 4) = Nat.fib (k + 2) + Nat.fib (k + 3) := Nat.fib_add_two
  unfold T
  rw [show Real.goldenRatio = phi from rfl, floor_succ_phi]
  simp only [show k + 2 + 1 = k + 3 by omega, show k + 2 + 2 = k + 4 by omega,
    show k + 1 + 1 = k + 2 by omega]
  rw [h4, h3]
  ring

private lemma T_zero_eq (v : ℕ) :
    T v 0 = v + M_val v ∧ T v 1 = v + 2 * M_val v := by
  unfold T
  rw [show Real.goldenRatio = phi from rfl, floor_succ_phi]
  simp only [Nat.fib_one, Nat.fib_two, Nat.reduceAdd, mul_one]
  have h3 : Nat.fib 3 = 2 := by decide
  rw [h3]
  constructor <;> ring

private lemma T_zero_diff (v : ℕ) :
    T v 1 - T v 0 = M_val v ∧ 2 * T v 0 - T v 1 = v := by
  have h := T_zero_eq v
  omega

private lemma T_step_diff_pos (v k : ℕ) :
    (T v (k + 1) : ℝ) - phi * (T v k : ℝ) = -(psi ^ (k + 1)) * (-(v + (M_val v : ℝ) * psi)) := by
  unfold T
  rw [show Real.goldenRatio = phi from rfl, floor_succ_phi]
  push_cast
  have h1 := fib_mul_phi (k + 1)
  have h2 := fib_mul_phi (k + 2)
  have h3 : (Nat.fib (k + 2) : ℝ) - phi * (Nat.fib (k + 1) : ℝ) = psi ^ (k + 1) := by linarith
  have h4 : (Nat.fib (k + 3) : ℝ) - phi * (Nat.fib (k + 2) : ℝ) = psi ^ (k + 2) := by linarith
  calc
    (v : ℝ) * (Nat.fib (k + 2) : ℝ) + (Nat.fib (k + 3) : ℝ) * (M_val v : ℝ) -
        phi * ((v : ℝ) * (Nat.fib (k + 1) : ℝ) + (Nat.fib (k + 2) : ℝ) * (M_val v : ℝ))
      = (v : ℝ) * ((Nat.fib (k + 2) : ℝ) - phi * (Nat.fib (k + 1) : ℝ)) +
          (M_val v : ℝ) * ((Nat.fib (k + 3) : ℝ) - phi * (Nat.fib (k + 2) : ℝ)) := by ring
    _ = (v : ℝ) * psi ^ (k + 1) + (M_val v : ℝ) * psi ^ (k + 2) := by rw [h3, h4]
    _ = -(psi ^ (k + 1)) * (-(v + (M_val v : ℝ) * psi)) := by ring

private lemma eta_bounds (v : ℕ) :
    0 < -((v : ℝ) + (M_val v : ℝ) * psi) ∧ -((v : ℝ) + (M_val v : ℝ) * psi) < 1 := by
  have ha := succ_mul_phi v
  have ha0 := (alpha_bounds v).1
  have ha1 := (alpha_bounds v).2
  have hlt : (v : ℝ) * phi < (M_val v : ℝ) := by push_cast at ha; linarith [one_lt_phi]
  have hgt : (M_val v : ℝ) < ((v + 1 : ℕ) : ℝ) * phi := by linarith
  have hmul : -((v : ℝ) + (M_val v : ℝ) * psi) * phi = (M_val v : ℝ) - (v : ℝ) * phi := by
    nlinarith [phi_mul_psi]
  have hpos : 0 < -((v : ℝ) + (M_val v : ℝ) * psi) := by nlinarith [phi_pos]
  have hlt1 : -((v : ℝ) + (M_val v : ℝ) * psi) * phi < phi := by
    push_cast at hgt; linarith
  have halt : -((v : ℝ) + (M_val v : ℝ) * psi) < 1 := by nlinarith [phi_pos]
  exact ⟨hpos, halt⟩

private lemma T_pair_inj_zero (w v k : ℕ)
    (h0 : T w 0 = T v k) (h1 : T w 1 = T v (k + 1)) :
    w = v ∧ 0 = k := by
  cases k with
  | zero =>
    have hw := T_zero_eq w
    have hv := T_zero_eq v
    simp only [zero_add] at h1
    exact ⟨by omega, rfl⟩
  | succ k' =>
    exfalso
    have he0 : (T v (k' + 2) : ℝ) - phi * (T v (k' + 1) : ℝ) =
        (T w 1 : ℝ) - phi * (T w 0 : ℝ) := by rw [h0, h1]
    rw [T_step_diff_pos w 0, T_step_diff_pos v (k' + 1), zero_add, pow_one] at he0
    have ⟨hetw0, _⟩ := eta_bounds w
    have ⟨hetv0, hetv1⟩ := eta_bounds v
    by_cases hodd : Odd (k' + 1)
    · have hnpsi : 0 < -psi := by
        have hgn : Real.goldenConj < 0 := Real.goldenConj_neg
        change psi < 0 at hgn
        linarith
      have hpos_rhs : 0 < (-psi) * -((w : ℝ) + (M_val w : ℝ) * psi) := mul_pos hnpsi hetw0
      have hpow_neg : psi ^ (k' + 1 + 1) = 1 / phi ^ (k' + 1 + 1) :=
        psi_pow_even (Odd.add_one hodd)
      have hle_lhs : -(psi ^ (k' + 1 + 1)) * -((v : ℝ) + (M_val v : ℝ) * psi) < 0 := by
        rw [hpow_neg]
        exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (one_div_pos.mpr (pow_pos phi_pos _))) hetv0
      exact absurd ((hpos_rhs.trans_eq he0.symm).trans hle_lhs) (lt_irrefl _)
    · rw [Nat.not_odd_iff_even] at hodd
      have hk'_pos : 1 ≤ k' := by
        cases k' with
        | zero => exfalso; exact Nat.not_even_one hodd
        | succ _ => omega
      obtain ⟨k'', hk''⟩ := Nat.exists_eq_add_of_le' hk'_pos
      have hstep : T v (k' + 2) = T v k' + T v (k' + 1) := T_pair_step v k'
      have hstep2 : T v (k' + 1) = T v (k' - 1) + T v k' := by
        have := T_pair_step v k''
        rw [show k'' + 2 = k' + 1 by omega, show k'' + 1 = k' by omega, show k'' = k' - 1 by omega] at this
        exact this
      have h0' : T w 0 = T v (k' + 1) := h0
      have h1' : T w 1 = T v (k' + 2) := h1
      have hw := T_zero_eq w
      have hk_rel : T v k' = M_val w := by omega
      have hk_rel2 : T v (k' - 1) = w := by omega
      have hdiff_v := T_step_diff_pos v (k' - 1)
      have hidx : k' - 1 + 1 = k' := by omega
      rw [hidx, hk_rel, hk_rel2] at hdiff_v
      have ha := succ_mul_phi w
      have ha1 := (alpha_bounds w).2
      have hM_gt : (M_val w : ℝ) - ((w + 1 : ℕ) : ℝ) * phi > -1 := by linarith
      have hk'_odd : Odd k' := by obtain ⟨r, hr⟩ := hodd; refine ⟨r - 1, by omega⟩
      rw [psi_pow_odd hk'_odd] at hdiff_v
      have hphi_le : 1 / phi ^ k' ≤ 1 / phi := by
        rw [one_div_le_one_div (pow_pos phi_pos k') phi_pos]
        exact le_self_pow₀ one_lt_phi.le (by omega)
      have h3 : 1 / phi = phi - 1 := by linarith [phi_add_psi, psi_eq_neg_inv]
      have h4 : 1 / phi ^ k' * -((v : ℝ) + (M_val v : ℝ) * psi) < 1 / phi := by
        calc
          1 / phi ^ k' * -((v : ℝ) + (M_val v : ℝ) * psi) < 1 / phi ^ k' * 1 :=
            mul_lt_mul_of_pos_left hetv1 (one_div_pos.mpr (pow_pos phi_pos _))
          _ = 1 / phi ^ k' := mul_one _
          _ ≤ 1 / phi := hphi_le
      push_cast at hM_gt
      linarith

private lemma T_pair_inj : ∀ s : ℕ, ∀ w m v k : ℕ, m + k ≤ s →
    T w m = T v k → T w (m + 1) = T v (k + 1) → w = v ∧ m = k
  | _, w, 0, v, k, _, h0, h1 => T_pair_inj_zero w v k h0 h1
  | _, w, m + 1, v, 0, _, h0, h1 => by
    have ⟨hvw, hkm⟩ := T_pair_inj_zero v w (m + 1) h0.symm h1.symm
    exact ⟨hvw.symm, hkm.symm⟩
  | 0, _, _ + 1, _, _ + 1, hs, _, _ => by omega
  | s + 1, w, m + 1, v, k + 1, hs, h0, h1 => by
    have h2w : T w (m + 1 + 1) = T w m + T w (m + 1) := T_pair_step w m
    have h2v : T v (k + 1 + 1) = T v k + T v (k + 1) := T_pair_step v k
    have ⟨hwv, hmk⟩ := T_pair_inj s w m v k (by omega) (by omega) h0
    exact ⟨hwv, by omega⟩

private lemma S_sum_eq (n j : ℕ) :
    T n j + T n (j + 2) = (2 * n + M_val n) * Nat.fib (j + 1) + (n + 3 * M_val n) * Nat.fib (j + 2) := by
  unfold T
  rw [show Real.goldenRatio = phi from rfl, floor_succ_phi]
  have h3 : Nat.fib (j + 3) = Nat.fib (j + 1) + Nat.fib (j + 2) := Nat.fib_add_two
  have h4 : Nat.fib (j + 4) = Nat.fib (j + 2) + Nat.fib (j + 3) := Nat.fib_add_two
  rw [h4, h3]
  ring

private lemma S_sum_shift (n m : ℕ) :
    T n (m + 2) + T n (m + 4) = (3 * n + 4 * M_val n) * Nat.fib (m + 1) +
      (4 * n + 7 * M_val n) * Nat.fib (m + 2) := by
  rw [S_sum_eq]
  have h3 : Nat.fib (m + 3) = Nat.fib (m + 1) + Nat.fib (m + 2) := Nat.fib_add_two
  have h4 : Nat.fib (m + 4) = Nat.fib (m + 2) + Nat.fib (m + 3) := Nat.fib_add_two
  rw [h4, h3]
  ring

private lemma S_sum_rec (n j : ℕ) :
    T n (j + 2) + T n (j + 4) = (T n j + T n (j + 2)) + (T n (j + 1) + T n (j + 3)) := by
  rw [S_sum_eq n (j + 2), S_sum_eq n j, S_sum_eq n (j + 1)]
  have h3 : Nat.fib (j + 3) = Nat.fib (j + 1) + Nat.fib (j + 2) := Nat.fib_add_two
  have h4 : Nat.fib (j + 4) = Nat.fib (j + 2) + Nat.fib (j + 3) := Nat.fib_add_two
  rw [h4, h3]
  ring

private lemma a_eq_A_of_gt (n : ℕ) (hgt : 1 / (2 * phi - 1) < alpha n) :
    a n = 2 * n + M_val n := by
  let A := 2 * n + M_val n
  let B := n + 3 * M_val n
  have hMA : M_val A = B := by
    rw [← floor_succ_phi A, Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg _) phi_pos.le)]
    have ha := succ_mul_phi n
    have ha1 := (alpha_bounds n).2
    have hdiff : ((A + 1 : ℕ) : ℝ) * phi - (B : ℝ) = (1 - phi) + alpha n * (3 - phi) := by
      push_cast [A, B] at ha ⊢
      nlinarith [phi_sq]
    have hupper : (1 - phi) + alpha n * (3 - phi) < 1 := by
      have h3 : 0 < 3 - phi := by linarith [phi_lt_two]
      have h1 : (1 - phi) + alpha n * (3 - phi) < (1 - phi) + 1 * (3 - phi) := by nlinarith
      have hphi32 : 3 / 2 < phi := by
        by_contra hle; push Not at hle
        have := mul_self_le_mul_self phi_pos.le hle
        nlinarith [phi_sq, one_lt_phi, show phi * phi = phi ^ 2 by ring]
      linarith
    have hlower : 0 < (1 - phi) + alpha n * (3 - phi) := by
      have hmul : ((1 - phi) + alpha n * (3 - phi)) * phi = -1 + alpha n * (2 * phi - 1) := by
        nlinarith [phi_sq]
      have h2gt : 1 < alpha n * (2 * phi - 1) := by rwa [← div_lt_iff₀ two_phi_sub_one_pos]
      nlinarith [phi_pos]
    push_cast [A, B] at hdiff ⊢; constructor <;> linarith
  have hS : ∀ j : ℕ, T n j + T n (j + 2) = T A j := by
    intro j
    rw [S_sum_eq]
    unfold T
    rw [show Real.goldenRatio = phi from rfl, floor_succ_phi A, hMA]
    dsimp only [A, B]
    ring
  have hmem : A ∈ {v : ℕ | ∃ j k : ℕ,
      T n j + T n (j + 2) = T v k ∧ T n (j + 1) + T n (j + 3) = T v (k + 1)} :=
    ⟨0, 0, hS 0, hS 1⟩
  have huniq : ∀ v ∈ {v : ℕ | ∃ j k : ℕ,
      T n j + T n (j + 2) = T v k ∧ T n (j + 1) + T n (j + 3) = T v (k + 1)}, v = A := by
    rintro v ⟨j, k, hk0, hk1⟩
    rw [hS j] at hk0
    rw [show T n (j + 1) + T n (j + 3) = T n (j + 1) + T n ((j + 1) + 2) by rfl, hS (j + 1)] at hk1
    exact (T_pair_inj (j + k) A j v k le_rfl hk0 hk1).1.symm
  have hset : {v : ℕ | ∃ j k : ℕ,
      T n j + T n (j + 2) = T v k ∧ T n (j + 1) + T n (j + 3) = T v (k + 1)} = {A} :=
    Set.eq_singleton_iff_unique_mem.mpr ⟨hmem, huniq⟩
  unfold a
  rw [hset]
  exact le_antisymm (Nat.sInf_le rfl) (le_csInf (Set.singleton_nonempty A) fun b hb => (Set.mem_singleton_iff.mp hb).ge)

private lemma a_eq_A2_of_lt (n : ℕ) (hlt : alpha n < 1 / (2 * phi - 1)) :
    a n = 3 * n + 4 * M_val n := by
  let A2 := 3 * n + 4 * M_val n
  let B2 := 4 * n + 7 * M_val n
  have hMA2 : M_val A2 = B2 := by
    rw [← floor_succ_phi A2, Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg _) phi_pos.le)]
    have ha := succ_mul_phi n
    have ha0 := (alpha_bounds n).1
    have hdiff : ((A2 + 1 : ℕ) : ℝ) * phi - (B2 : ℝ) = (4 - 2 * phi) + alpha n * (7 - 4 * phi) := by
      push_cast [A2, B2] at ha ⊢
      nlinarith [phi_sq]
    have h74 : 0 < 7 - 4 * phi := by
      have : phi < 7 / 4 := by
        by_contra hge; push Not at hge
        have := mul_self_le_mul_self (by norm_num) hge
        nlinarith [phi_sq, show phi * phi = phi ^ 2 by ring]
      linarith
    have hlower : 0 < (4 - 2 * phi) + alpha n * (7 - 4 * phi) := by
      have h42 : 0 < 4 - 2 * phi := by linarith [phi_lt_two]
      nlinarith
    have hupper : (4 - 2 * phi) + alpha n * (7 - 4 * phi) < 1 := by
      have h2lt : alpha n * (2 * phi - 1) < 1 := by rwa [← lt_div_iff₀ two_phi_sub_one_pos]
      have hmul : ((4 - 2 * phi) + alpha n * (7 - 4 * phi)) * (2 * phi - 1) < 2 * phi - 1 := by
        have halg : (4 - 2 * phi) * (2 * phi - 1) + (7 - 4 * phi) = 2 * phi - 1 := by
          nlinarith [phi_sq]
        have hstep : (4 - 2 * phi) * (2 * phi - 1) + (alpha n * (2 * phi - 1)) * (7 - 4 * phi) <
            (4 - 2 * phi) * (2 * phi - 1) + 1 * (7 - 4 * phi) := by nlinarith
        linarith
      nlinarith [two_phi_sub_one_pos]
    push_cast [A2, B2] at hdiff ⊢; constructor <;> linarith
  have hS : ∀ m : ℕ, T n (m + 2) + T n (m + 4) = T A2 m := by
    intro m
    rw [S_sum_shift]
    unfold T
    rw [show Real.goldenRatio = phi from rfl, floor_succ_phi A2, hMA2]
    dsimp only [A2, B2]
    ring
  have hmem : A2 ∈ {v : ℕ | ∃ j k : ℕ,
      T n j + T n (j + 2) = T v k ∧ T n (j + 1) + T n (j + 3) = T v (k + 1)} :=
    ⟨2, 0, hS 0, hS 1⟩
  have huniq : ∀ v ∈ {v : ℕ | ∃ j k : ℕ,
      T n j + T n (j + 2) = T v k ∧ T n (j + 1) + T n (j + 3) = T v (k + 1)}, v = A2 := by
    rintro v ⟨j, k, hk0, hk1⟩
    match j with
    | 0 =>
      exfalso
      have hk2 : T n 2 + T n 4 = T v (k + 2) := by
        rw [S_sum_rec n 0, hk0, hk1, T_pair_step]
      have hk3 : T n 3 + T n 5 = T v (k + 3) := by
        rw [S_sum_rec n 1, hk1, hk2, T_pair_step v (k + 1)]
      rw [hS 0] at hk2; rw [hS 1] at hk3
      have h0k := (T_pair_inj (k + 2) A2 0 v (k + 2) (by omega) hk2 hk3).2
      omega
    | 1 =>
      exfalso
      have hk2 : T n 2 + T n 4 = T v (k + 1) := hk1
      have hk3 : T n 3 + T n 5 = T v (k + 2) := by
        rw [S_sum_rec n 1, hk0, hk1, T_pair_step]
      rw [hS 0] at hk2; rw [hS 1] at hk3
      have h0k := (T_pair_inj (k + 1) A2 0 v (k + 1) (by omega) hk2 hk3).2
      omega
    | m + 2 =>
      rw [hS m] at hk0
      rw [show T n (m + 2 + 1) + T n (m + 2 + 3) = T n ((m + 1) + 2) + T n ((m + 1) + 4) by rfl,
        hS (m + 1)] at hk1
      exact (T_pair_inj (m + k) A2 m v k le_rfl hk0 hk1).1.symm
  have hset : {v : ℕ | ∃ j k : ℕ,
      T n j + T n (j + 2) = T v k ∧ T n (j + 1) + T n (j + 3) = T v (k + 1)} = {A2} :=
    Set.eq_singleton_iff_unique_mem.mpr ⟨hmem, huniq⟩
  unfold a
  rw [hset]
  exact le_antisymm (Nat.sInf_le rfl) (le_csInf (Set.singleton_nonempty A2) fun b hb => (Set.mem_singleton_iff.mp hb).ge)

private lemma inv_phi2_lt_thresh : 1 / phi ^ 2 < 1 / (2 * phi - 1) := by
  rw [one_div_lt_one_div (pow_pos phi_pos 2) two_phi_sub_one_pos]
  linarith [phi_sq, phi_lt_two]

end OMA.P_oeis_a126892

open OMA.S_oeis_a126892 OMA.P_oeis_a126892

theorem OMA.solution : type_of% @OMA.S_oeis_a126892.main := by
  intro H h0 hrec n
  have hHG : ∀ m : ℕ, H m = G m := H_eq_G H h0 hrec
  refine ⟨fun h2 => ?_, fun h2 hei => ?_, fun h2 hno => ?_⟩
  · have ha2 := alpha_lt_inv_phi2_of_mem n h2
    have hlt := ha2.trans inv_phi2_lt_thresh
    rw [a_eq_A2_of_lt n hlt, hHG n, hHG (n - G n)]
    obtain ⟨hGu, hGle⟩ := G_in_Z2 n h2
    have hle_sub := G_le_self (n - G n)
    rw [hGu]
    have hMG : M_val n = n + 1 + G n := by
      have := n_succ_le_M_val n
      unfold G; omega
    omega
  · have halt := (alpha_lt_thresh_iff n h2).1.mpr hei
    have ha_n := a_eq_A2_of_lt n halt
    have hM := (M_val_succ_cases n).2 h2
    have halt1 : alpha (n + 1) < 1 / (2 * phi - 1) := by
      have hp2 : 0 < 1 / phi ^ 2 := one_div_pos.mpr (pow_pos phi_pos 2)
      linarith [hM.2]
    have ha_n1 := a_eq_A2_of_lt (n + 1) halt1
    rw [ha_n, ha_n1, hM.1]
    omega
  · have hth := alpha_lt_thresh_iff n h2
    have hnot : ¬ alpha n < 1 / (2 * phi - 1) := fun hc => hno (hth.1.mp hc)
    have hgt : 1 / (2 * phi - 1) < alpha n := lt_of_le_of_ne (not_lt.mp hnot) hth.2.symm
    rw [a_eq_A_of_gt n hgt, hHG n, hHG (G n)]
    have hGG := G_in_not_Z2 n h2
    have hle_gg := G_le_self (G n)
    have hMG : M_val n = n + 1 + G n := by
      have := n_succ_le_M_val n
      unfold G; omega
    omega
