import OMAStatements.S_oeis_a214799

namespace P_oeis_a214799

open OMA.S_oeis_a214799

def pt : Fin 13 → Fin 3 × Fin 3 × Fin 3
  | ⟨0, _⟩ => (0, 0, 1)
  | ⟨1, _⟩ => (0, 1, 0)
  | ⟨2, _⟩ => (0, 1, 1)
  | ⟨3, _⟩ => (0, 1, 2)
  | ⟨4, _⟩ => (1, 0, 0)
  | ⟨5, _⟩ => (1, 0, 1)
  | ⟨6, _⟩ => (1, 0, 2)
  | ⟨7, _⟩ => (1, 1, 0)
  | ⟨8, _⟩ => (1, 1, 1)
  | ⟨9, _⟩ => (1, 1, 2)
  | ⟨10, _⟩ => (1, 2, 0)
  | ⟨11, _⟩ => (1, 2, 1)
  | ⟨12, _⟩ => (1, 2, 2)

def inc (u v : Fin 13) : Bool :=
  ((pt u).1.1 * (pt v).1.1 + (pt u).2.1.1 * (pt v).2.1.1 + (pt u).2.2.1 * (pt v).2.2.1) % 3 == 0

def edges52 : Finset (Fin 13 × Fin 13) :=
  Finset.univ.filter (fun p => inc p.1 p.2 = true)

lemma edges52_card : edges52.card = 52 := by decide

lemma unique_common_line :
    ∀ u1 u2 : Fin 13, u1 ≠ u2 →
      (Finset.univ.filter (fun v : Fin 13 => inc u1 v && inc u2 v)).card ≤ 1 := by
  decide

lemma edges52_C4_free :
    ∀ e1 ∈ edges52, ∀ e2 ∈ edges52,
      e1.1 ≠ e2.1 → e1.2 ≠ e2.2 → ¬ (inc e1.1 e2.2 = true ∧ inc e2.1 e1.2 = true) := by
  intro e1 he1 e2 he2 hu hv ⟨h12, h21⟩
  have h11 : inc e1.1 e1.2 = true := (Finset.mem_filter.1 he1).2
  have h22 : inc e2.1 e2.2 = true := (Finset.mem_filter.1 he2).2
  have hle := unique_common_line e1.1 e2.1 hu
  have hm1 : e1.2 ∈ Finset.univ.filter (fun v : Fin 13 => inc e1.1 v && inc e2.1 v) := by
    simp [h11, h21]
  have hm2 : e2.2 ∈ Finset.univ.filter (fun v : Fin 13 => inc e1.1 v && inc e2.1 v) := by
    simp [h12, h22]
  exact hv (Finset.card_le_one.1 hle e1.2 hm1 e2.2 hm2)

def val (p : Fin 13 × Fin 13) : ℕ :=
  2 ^ p.1.1 * 3 ^ (12 - p.1.1) * 5 ^ p.2.1 * 7 ^ (12 - p.2.1)

lemma val_pos (p : Fin 13 × Fin 13) : 0 < val p := by
  unfold val; positivity

lemma val_lt_bound (e : Fin 13 × Fin 13) : val e < 15 * 2 ^ (52 - 3) := by
  have h1 : 2 ^ e.1.1 * 3 ^ (12 - e.1.1) ≤ 3 ^ 12 := by
    calc 2 ^ e.1.1 * 3 ^ (12 - e.1.1) ≤ 3 ^ e.1.1 * 3 ^ (12 - e.1.1) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
      _ = 3 ^ (e.1.1 + (12 - e.1.1)) := (Nat.pow_add 3 _ _).symm
      _ = 3 ^ 12 := by congr 1; have := e.1.2; omega
  have h2 : 5 ^ e.2.1 * 7 ^ (12 - e.2.1) ≤ 7 ^ 12 := by
    calc 5 ^ e.2.1 * 7 ^ (12 - e.2.1) ≤ 7 ^ e.2.1 * 7 ^ (12 - e.2.1) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
      _ = 7 ^ (e.2.1 + (12 - e.2.1)) := (Nat.pow_add 7 _ _).symm
      _ = 7 ^ 12 := by congr 1; have := e.2.2; omega
  have h3 : val e ≤ 3 ^ 12 * 7 ^ 12 := by
    unfold val; rw [mul_assoc (2 ^ e.1.1 * 3 ^ (12 - e.1.1))]; exact Nat.mul_le_mul h1 h2
  have h4 : 3 ^ 12 * 7 ^ 12 < 15 * 2 ^ (52 - 3) := by norm_num
  omega

lemma val_fact (p : Fin 13 × Fin 13) :
    (val p).factorization 2 = p.1.1 ∧
    (val p).factorization 3 = 12 - p.1.1 ∧
    (val p).factorization 5 = p.2.1 ∧
    (val p).factorization 7 = 12 - p.2.1 := by
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have hp3 : Nat.Prime 3 := Nat.prime_three
  have hp5 : Nat.Prime 5 := by norm_num
  have hp7 : Nat.Prime 7 := by norm_num
  have h1 : 2 ^ p.1.1 ≠ 0 := by positivity
  have h2 : 3 ^ (12 - p.1.1) ≠ 0 := by positivity
  have h3 : 5 ^ p.2.1 ≠ 0 := by positivity
  have h4 : 7 ^ (12 - p.2.1) ≠ 0 := by positivity
  have h12 : 2 ^ p.1.1 * 3 ^ (12 - p.1.1) ≠ 0 := by positivity
  have h123 : 2 ^ p.1.1 * 3 ^ (12 - p.1.1) * 5 ^ p.2.1 ≠ 0 := by positivity
  unfold val
  rw [Nat.factorization_mul h123 h4, Nat.factorization_mul h12 h3, Nat.factorization_mul h1 h2]
  simp [hp2.factorization_pow, hp3.factorization_pow, hp5.factorization_pow, hp7.factorization_pow]

lemma val_inj : Function.Injective val := by
  intro p q h
  have hp := val_fact p
  have hq := val_fact q
  have h2 := congrArg (fun k => k.factorization 2) h
  have h5 := congrArg (fun k => k.factorization 5) h
  ext
  · omega
  · omega

def S52 : Finset ℕ := edges52.image val

lemma S52_card : S52.card = 52 := by
  rw [S52, Finset.card_image_of_injective _ val_inj, edges52_card]

lemma S52_good : Good S52 := by
  refine ⟨?_, ?_⟩
  · intro x hx
    rcases Finset.mem_image.1 hx with ⟨e, _, rfl⟩
    exact val_pos e
  · intro a ha b hb c hc d hd hab hcd hgcd
    rcases Finset.mem_image.1 ha with ⟨e1, he1, rfl⟩
    rcases Finset.mem_image.1 hb with ⟨e2, he2, rfl⟩
    rcases Finset.mem_image.1 hc with ⟨e3, he3, rfl⟩
    rcases Finset.mem_image.1 hd with ⟨e4, he4, rfl⟩
    have hpos1 := (val_pos e1).ne'
    have hpos2 := (val_pos e2).ne'
    have hpos3 := (val_pos e3).ne'
    have hpos4 := (val_pos e4).ne'
    have hg2 := congrArg (fun k => k.factorization 2) hgcd
    have hg3 := congrArg (fun k => k.factorization 3) hgcd
    have hg5 := congrArg (fun k => k.factorization 5) hgcd
    have hg7 := congrArg (fun k => k.factorization 7) hgcd
    rw [Nat.factorization_gcd hpos1 hpos2, Nat.factorization_gcd hpos3 hpos4] at hg2 hg3 hg5 hg7
    simp only [Finsupp.inf_apply] at hg2 hg3 hg5 hg7
    have hf1 := val_fact e1; have hf2 := val_fact e2
    have hf3 := val_fact e3; have hf4 := val_fact e4
    rw [hf1.1, hf2.1, hf3.1, hf4.1] at hg2
    rw [hf1.2.1, hf2.2.1, hf3.2.1, hf4.2.1] at hg3
    rw [hf1.2.2.1, hf2.2.2.1, hf3.2.2.1, hf4.2.2.1] at hg5
    rw [hf1.2.2.2, hf2.2.2.2, hf3.2.2.2, hf4.2.2.2] at hg7
    have hu : (e1.1 = e3.1 ∧ e2.1 = e4.1) ∨ (e1.1 = e4.1 ∧ e2.1 = e3.1) := by
      have h13 : e1.1.1 < 13 := e1.1.2
      have h23 : e2.1.1 < 13 := e2.1.2
      have h33 : e3.1.1 < 13 := e3.1.2
      have h43 : e4.1.1 < 13 := e4.1.2
      rcases (show (e1.1.1 = e3.1.1 ∧ e2.1.1 = e4.1.1) ∨ (e1.1.1 = e4.1.1 ∧ e2.1.1 = e3.1.1) by omega) with
        ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨Fin.ext h1, Fin.ext h2⟩
      · exact Or.inr ⟨Fin.ext h1, Fin.ext h2⟩
    have hv : (e1.2 = e3.2 ∧ e2.2 = e4.2) ∨ (e1.2 = e4.2 ∧ e2.2 = e3.2) := by
      have h13 : e1.2.1 < 13 := e1.2.2
      have h23 : e2.2.1 < 13 := e2.2.2
      have h33 : e3.2.1 < 13 := e3.2.2
      have h43 : e4.2.1 < 13 := e4.2.2
      rcases (show (e1.2.1 = e3.2.1 ∧ e2.2.1 = e4.2.1) ∨ (e1.2.1 = e4.2.1 ∧ e2.2.1 = e3.2.1) by omega) with
        ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨Fin.ext h1, Fin.ext h2⟩
      · exact Or.inr ⟨Fin.ext h1, Fin.ext h2⟩
    have hinc3 : inc e3.1 e3.2 = true := (Finset.mem_filter.1 he3).2
    have hinc4 : inc e4.1 e4.2 = true := (Finset.mem_filter.1 he4).2
    rcases hu with ⟨hu1, hu2⟩ | ⟨hu1, hu2⟩ <;> rcases hv with ⟨hv1, hv2⟩ | ⟨hv1, hv2⟩
    · have h1 : e1 = e3 := Prod.ext hu1 hv1
      have h2 : e2 = e4 := Prod.ext hu2 hv2
      subst h1 h2; exact ⟨rfl, rfl⟩
    · by_cases hEq1 : e1.1 = e2.1
      · have h1 : e1 = e4 := Prod.ext (hEq1.trans hu2) hv1
        have h2 : e2 = e3 := Prod.ext (hEq1.symm.trans hu1) hv2
        subst h1 h2; omega
      · by_cases hEq2 : e1.2 = e2.2
        · have h1 : e1 = e3 := Prod.ext hu1 (hEq2.trans hv2)
          have h2 : e2 = e4 := Prod.ext hu2 (hEq2.symm.trans hv1)
          subst h1 h2; exact ⟨rfl, rfl⟩
        · exfalso
          apply edges52_C4_free e1 he1 e2 he2 hEq1 hEq2
          rw [hu1, hu2, hv1, hv2]
          exact ⟨hinc3, hinc4⟩
    · by_cases hEq1 : e1.1 = e2.1
      · have h1 : e1 = e3 := Prod.ext (hEq1.trans hu2) hv1
        have h2 : e2 = e4 := Prod.ext (hEq1.symm.trans hu1) hv2
        subst h1 h2; exact ⟨rfl, rfl⟩
      · by_cases hEq2 : e1.2 = e2.2
        · have h1 : e1 = e4 := Prod.ext hu1 (hEq2.trans hv2)
          have h2 : e2 = e3 := Prod.ext hu2 (hEq2.symm.trans hv1)
          subst h1 h2; omega
        · exfalso
          apply edges52_C4_free e1 he1 e2 he2 hEq1 hEq2
          rw [hu1, hu2, hv1, hv2]
          exact ⟨hinc4, hinc3⟩
    · have h1 : e1 = e4 := Prod.ext hu1 hv1
      have h2 : e2 = e3 := Prod.ext hu2 hv2
      subst h1 h2; omega

theorem not_main : ¬ (type_of% @OMA.S_oeis_a214799.main) := by
  intro hmain
  have h52 := hmain 52 (by omega)
  have hne : S52.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h; have hc := S52_card; rw [h] at hc; norm_num at hc
  let M := S52.max' hne
  have hM_mem : M ∈ S52 := Finset.max'_mem S52 hne
  have hM_ge : ∀ x ∈ S52, x ≤ M := fun x hx => Finset.le_max' S52 x hx
  have hM_in : M ∈ {m : ℕ | ∃ S : Finset ℕ, S.card = 52 ∧ Good S ∧ m ∈ S ∧ ∀ x ∈ S, x ≤ m} :=
    ⟨S52, S52_card, S52_good, hM_mem, hM_ge⟩
  have hle : 15 * 2 ^ (52 - 3) ≤ M := h52.2 hM_in
  rcases Finset.mem_image.1 hM_mem with ⟨e, _, hMe⟩
  have hlt := val_lt_bound e
  omega

end P_oeis_a214799

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a214799.main) :=
  P_oeis_a214799.not_main
