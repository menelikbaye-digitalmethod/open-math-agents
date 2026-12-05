import OMAStatements.S_mo_336335
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_336335.main) := by
  intro h
  obtain ⟨C, P, hC, hmain⟩ := h 2
  obtain ⟨p1, hp1le, hp1⟩ := Nat.exists_infinite_primes (max P (Nat.ceil (4 * C) + 1))
  obtain ⟨p2, hp2le, hp2⟩ := Nat.exists_infinite_primes (p1 + 1)
  have hcop : Nat.Coprime p2 p1 := by
    rw [Nat.coprime_primes hp2 hp1]; omega
  have hbez := Nat.gcd_eq_gcd_ab p2 p1
  rw [hcop] at hbez
  set a := Nat.gcdA p2 p1
  set c := Nat.gcdB p2 p1
  let A : Matrix (Fin 2) (Fin 2) ℤ := !![a, (p1 : ℤ) - a; -c, (p2 : ℤ) + c]
  have hdet : A.det = 1 := by
    simp only [A, Matrix.det_fin_two_of]
    push_cast at hbez
    linarith
  let p : Fin 2 → ℕ := ![p1, p2]
  let N : Fin 2 → ℕ := fun _ => p1
  have hpi : ∀ i, (p i).Prime ∧ P ≤ p i := by
    intro i; fin_cases i
    · exact ⟨hp1, le_of_max_le_left hp1le⟩
    · exact ⟨hp2, by have := le_of_max_le_left hp1le; simp [p]; omega⟩
  have hinj : Function.Injective p := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [p]
  obtain ⟨σ, hσ⟩ := hmain A p N (by rw [hdet]; norm_num) hpi hinj
  -- lower bound on card
  let emb : Fin (p1 + 1) → OMA.S_mo_336335.Points A p N := fun t =>
    ⟨fun _ => t, by
      intro i
      fin_cases i
      · refine ⟨(t : ℤ), ?_⟩
        simp [A, p, Fin.sum_univ_two]; ring
      · refine ⟨(t : ℤ), ?_⟩
        simp [A, p, Fin.sum_univ_two]; ring⟩
  have hfin : Finite (OMA.S_mo_336335.Points A p N) := by
    unfold OMA.S_mo_336335.Points; infer_instance
  have hcard : p1 + 1 ≤ Nat.card (OMA.S_mo_336335.Points A p N) := by
    have := Nat.card_le_card_of_injective emb (by
      intro s t hst
      have := congrArg (fun x : OMA.S_mo_336335.Points A p N => x.1 0) hst
      simpa [emb] using this)
    simpa using this
  have hfac : ∀ i, ((N i : ℝ) / (p (σ i) : ℝ) + 1) ≤ 2 := by
    intro i
    have hpos : (0 : ℝ) < p (σ i) := by
      have := (hpi (σ i)).1.pos; exact_mod_cast this
    have hle : (p1 : ℝ) ≤ p (σ i) := by
      have : p1 ≤ p (σ i) := by
        generalize σ i = j
        fin_cases j <;> simp [p]; omega
      exact_mod_cast this
    have : (N i : ℝ) / (p (σ i) : ℝ) ≤ 1 := by
      rw [div_le_one hpos]; simpa [N] using hle
    linarith
  have hprod : ∏ i, ((N i : ℝ) / (p (σ i) : ℝ) + 1) ≤ 4 := by
    rw [Fin.prod_univ_two]
    have h0 := hfac 0
    have h1 := hfac 1
    have n0 : (0 : ℝ) ≤ (N 0 : ℝ) / (p (σ 0) : ℝ) + 1 := by positivity
    have n1 : (0 : ℝ) ≤ (N 1 : ℝ) / (p (σ 1) : ℝ) + 1 := by positivity
    nlinarith
  rw [hdet] at hσ
  simp only [Int.natAbs_one, Nat.cast_one, mul_one] at hσ
  have h4C : (4 * C) < p1 + 1 := by
    have h1 : Nat.ceil (4 * C) + 1 ≤ p1 := le_of_max_le_right hp1le
    have h2 : (4 * C) ≤ Nat.ceil (4 * C) := Nat.le_ceil _
    have h3 : ((Nat.ceil (4 * C) : ℕ) : ℝ) + 1 ≤ p1 := by exact_mod_cast h1
    linarith
  have hc : ((p1 + 1 : ℕ) : ℝ) ≤ Nat.card (OMA.S_mo_336335.Points A p N) := by exact_mod_cast hcard
  push_cast at hc
  nlinarith
