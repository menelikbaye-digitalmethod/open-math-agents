import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R3

namespace A

open scoped Classical
open Finset

theorem a {p : ℕ} [NeZero p] (E : Finset (ZMod p)) (x : ZMod p) :
    (univ.filter (fun s => x - s ∈ E)).card = E.card := by
  have h : (univ.filter (fun s => x - s ∈ E)) = E.map (Equiv.subLeft x).toEmbedding := by
    ext s
    simp only [mem_filter, mem_univ, true_and, mem_map_equiv]
    simp [Equiv.subLeft, neg_add_eq_sub]
  rw [h, card_map]

theorem b {p : ℕ} [NeZero p] (E : Finset (ZMod p)) (U : Finset (ZMod p)) :
    ∃ s : ZMod p, ((U.filter (fun x => x - s ∉ E)).card : ℝ)
      ≤ (U.card : ℝ) * (1 - (E.card : ℝ) / p) := by
  have hsum : ∑ s : ZMod p, (U.filter (fun x => x - s ∈ E)).card = U.card * E.card := by
    simp only [card_filter]
    rw [sum_comm]
    have : ∀ x ∈ U, ∑ s : ZMod p, (if x - s ∈ E then 1 else 0) = E.card := by
      intro x _
      rw [← card_filter]
      exact a E x
    rw [sum_congr rfl this, sum_const, smul_eq_mul]
  obtain ⟨s, _, hs⟩ := exists_le_of_sum_le (s := (univ : Finset (ZMod p)))
    (f := fun _ => U.card * E.card) (g := fun s => (U.filter (fun x => x - s ∈ E)).card * p)
    univ_nonempty (by
      have hr : ∑ i, (U.filter (fun x => x - i ∈ E)).card * p = U.card * E.card * p := by
        rw [← sum_mul, hsum]
      rw [hr, sum_const, card_univ, ZMod.card, smul_eq_mul]
      exact le_of_eq (by ring))
  refine ⟨s, ?_⟩
  have hsplit := card_filter_add_card_filter_not (s := U) (fun x => x - s ∈ E)
  have hp : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hs' : ((U.card : ℝ) * E.card) ≤ ((U.filter (fun x => x - s ∈ E)).card : ℝ) * p := by
    exact_mod_cast hs
  have hsplit' : ((U.filter (fun x => x - s ∈ E)).card : ℝ)
      + ((U.filter (fun x => ¬ (x - s ∈ E))).card : ℝ) = U.card := by
    exact_mod_cast hsplit
  rw [mul_sub, mul_one, mul_div_assoc', le_sub_iff_add_le]
  have : ((U.filter (fun x => x - s ∉ E)).card : ℝ) + (U.card : ℝ) * E.card / p ≤ U.card := by
    have : (U.card : ℝ) * E.card / p ≤ ((U.filter (fun x => x - s ∈ E)).card : ℝ) := by
      rw [div_le_iff₀ hp]; exact hs'
    linarith
  linarith

def c {p : ℕ} [NeZero p] (E : Finset (ZMod p)) (L : List (ZMod p)) : Finset (ZMod p) :=
  univ.filter (fun x => ∀ s ∈ L, x - s ∉ E)

theorem d {p : ℕ} [NeZero p] (E : Finset (ZMod p)) (n : ℕ) :
    ∃ L : List (ZMod p), L.length = n ∧
      ((c E L).card : ℝ) ≤ (p : ℝ) * (1 - (E.card : ℝ) / p) ^ n := by
  have hp : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have ha : (0 : ℝ) ≤ 1 - (E.card : ℝ) / p := by
    have hE : E.card ≤ p := by
      have := card_le_univ E
      rwa [ZMod.card] at this
    have : (E.card : ℝ) / p ≤ 1 := by
      rw [div_le_one hp]; exact_mod_cast hE
    linarith
  induction n with
  | zero =>
    refine ⟨[], rfl, ?_⟩
    simp only [pow_zero, mul_one]
    have := card_le_univ (c E [])
    rw [ZMod.card] at this
    exact_mod_cast this
  | succ n ih =>
    obtain ⟨L, hL, hc⟩ := ih
    obtain ⟨s, hs⟩ := b E (c E L)
    refine ⟨s :: L, by simp [hL], ?_⟩
    have heq : c E (s :: L) = (c E L).filter (fun x => x - s ∉ E) := by
      ext x
      simp only [c, mem_filter, mem_univ, true_and, List.forall_mem_cons]
      tauto
    rw [heq]
    calc _ ≤ _ := hs
      _ ≤ (p : ℝ) * (1 - (E.card : ℝ) / p) ^ n * (1 - (E.card : ℝ) / p) :=
          mul_le_mul_of_nonneg_right hc ha
      _ = _ := by ring

theorem e (p : ℕ) (hp : p.Prime) (E : Finset (ZMod p)) (hE : E.Nonempty) :
    ∃ (q : ℕ) (t : Fin q → ZMod p),
      q ≤ Nat.ceil (((p : ℝ) / (E.card : ℝ)) * Real.log ((p : ℝ) + 1)) ∧
      ∀ x : ZMod p, ∃ i : Fin q, x - t i ∈ E := by
  have : NeZero p := ⟨hp.ne_zero⟩
  set n := Nat.ceil (((p : ℝ) / (E.card : ℝ)) * Real.log ((p : ℝ) + 1)) with hn
  obtain ⟨L, hL, hc⟩ := d E n
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hEc : (0 : ℝ) < E.card := by exact_mod_cast hE.card_pos
  set a : ℝ := (E.card : ℝ) / p with ha
  have ha0 : 0 < a := div_pos hEc hpR
  have h1 : (1 - a) ^ n ≤ Real.exp (-(a * n)) := by
    have hb : 0 ≤ 1 - a := by
      have hE' : E.card ≤ p := by
        have := card_le_univ E
        rwa [ZMod.card] at this
      have : a ≤ 1 := by
        rw [ha, div_le_one hpR]; exact_mod_cast hE'
      linarith
    have : 1 - a ≤ Real.exp (-a) := by
      have := Real.add_one_le_exp (-a); linarith
    calc (1 - a) ^ n ≤ Real.exp (-a) ^ n := pow_le_pow_left₀ hb this n
      _ = Real.exp (-(a * n)) := by
        rw [← Real.exp_nat_mul]; ring_nf
  have h2 : Real.log ((p : ℝ) + 1) ≤ a * n := by
    have := Nat.le_ceil (((p : ℝ) / (E.card : ℝ)) * Real.log ((p : ℝ) + 1))
    rw [← hn] at this
    calc Real.log ((p : ℝ) + 1)
        = a * (((p : ℝ) / (E.card : ℝ)) * Real.log ((p : ℝ) + 1)) := by
          rw [ha]; field_simp
      _ ≤ a * n := mul_le_mul_of_nonneg_left this ha0.le
  have h3 : Real.exp (-(a * n)) ≤ ((p : ℝ) + 1)⁻¹ := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < (p : ℝ) + 1), ← Real.exp_neg]
    exact Real.exp_le_exp.2 (by linarith)
  have hlt : ((c E L).card : ℝ) < 1 := by
    calc ((c E L).card : ℝ) ≤ (p : ℝ) * (1 - a) ^ n := hc
      _ ≤ (p : ℝ) * ((p : ℝ) + 1)⁻¹ := mul_le_mul_of_nonneg_left (h1.trans h3) hpR.le
      _ < 1 := by
        rw [← div_eq_mul_inv, div_lt_one (by positivity)]; linarith
  have h0 : (c E L).card = 0 := by
    have : (c E L).card < 1 := by exact_mod_cast hlt
    omega
  refine ⟨L.length, L.get, le_of_eq hL, ?_⟩
  intro x
  have hx : x ∉ c E L := by
    rw [card_eq_zero] at h0; rw [h0]; exact notMem_empty x
  simp only [c, mem_filter, mem_univ, true_and, not_forall, not_not] at hx
  obtain ⟨s, hsL, hsE⟩ := hx
  obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hsL
  exact ⟨i, hsE⟩

end A

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H2_R3.H1 :=
  A.e
