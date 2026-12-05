import OMAReductions.R_wpc_vp_vs_vnp_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
# Proof of `wpc-vp-vs-vnp.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1`

Proves that over every field `K`, the explicit independent-set-count multilinear polynomial
family `p n` belongs to `IsVNP` via the explicit `5 * n`-gate VP verifier
`g n = ∏ k : Fin n, factor n k` on `m = Nat.sqrt n` Boolean witness variables.
-/

namespace OMA.VPVNPIndepSetH1

open OMA.S_wpc_vp_vs_vnp
open scoped Classical

private lemma computes_X {F σ : Type*} [Field F] (j : σ) :
    Computes (F := F) 0 (MvPolynomial.X j) :=
  ⟨Fin.elim0, Or.inl ⟨j, rfl⟩, fun i => Fin.elim0 i⟩

private lemma computes_C {F σ : Type*} [Field F] (a : F) :
    Computes (F := F) 0 (MvPolynomial.C (σ := σ) a) :=
  ⟨Fin.elim0, Or.inr (Or.inl ⟨a, rfl⟩), fun i => Fin.elim0 i⟩

private lemma computes_op {F σ : Type*} [Field F] {s₁ s₂ : ℕ} {p q r : MvPolynomial σ F}
    (hp : Computes s₁ p) (hq : Computes s₂ q)
    (hop : r = p + q ∨ r = p - q ∨ r = p * q) :
    Computes (s₁ + s₂ + 1) r := by
  obtain ⟨v₁, hp₁, hv₁⟩ := hp
  obtain ⟨v₂, hq₂, hv₂⟩ := hq
  let v : Fin (s₁ + s₂ + 1) → MvPolynomial σ F := fun i =>
    if h₁ : i.val < s₁ then v₁ ⟨i.val, h₁⟩
    else if h₂ : i.val < s₁ + s₂ then v₂ ⟨i.val - s₁, by omega⟩
    else r
  have lift₁ : ∀ {k k' : ℕ} {x : MvPolynomial σ F}, k ≤ k' →
      ((∃ j : σ, MvPolynomial.X j = x) ∨ (∃ a : F, MvPolynomial.C a = x) ∨
        ∃ j : Fin s₁, j.val < k ∧ v₁ j = x) →
      ((∃ j : σ, MvPolynomial.X j = x) ∨ (∃ a : F, MvPolynomial.C a = x) ∨
        ∃ j : Fin (s₁ + s₂ + 1), j.val < k' ∧ v j = x) := by
    intro k k' x hk hx
    rcases hx with h | h | ⟨j, hj, rfl⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr ⟨⟨j.val, by have := j.isLt; omega⟩, lt_of_lt_of_le hj hk, ?_⟩)
      dsimp only [v]
      rw [dif_pos j.isLt]
  have lift₂ : ∀ {k k' : ℕ} {x : MvPolynomial σ F}, s₁ + k ≤ k' →
      ((∃ j : σ, MvPolynomial.X j = x) ∨ (∃ a : F, MvPolynomial.C a = x) ∨
        ∃ j : Fin s₂, j.val < k ∧ v₂ j = x) →
      ((∃ j : σ, MvPolynomial.X j = x) ∨ (∃ a : F, MvPolynomial.C a = x) ∨
        ∃ j : Fin (s₁ + s₂ + 1), j.val < k' ∧ v j = x) := by
    intro k k' x hk hx
    rcases hx with h | h | ⟨j, hj, rfl⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr ⟨⟨s₁ + j.val, by have := j.isLt; omega⟩, by dsimp only; omega, ?_⟩)
      dsimp only [v]
      rw [dif_neg (by omega), dif_pos (by have := j.isLt; omega)]
      congr 1
      ext
      dsimp only
      omega
  refine ⟨v, ?_, ?_⟩
  · refine Or.inr (Or.inr ⟨⟨s₁ + s₂, by omega⟩, by dsimp only; omega, ?_⟩)
    dsimp only [v]
    rw [dif_neg (by omega), dif_neg (by omega)]
  · intro i
    by_cases h₁ : i.val < s₁
    · obtain ⟨a, b, ha, hb, hab⟩ := hv₁ ⟨i.val, h₁⟩
      refine ⟨a, b, lift₁ le_rfl ha, lift₁ le_rfl hb, ?_⟩
      dsimp only [v]
      rw [dif_pos h₁]
      exact hab
    · by_cases h₂ : i.val < s₁ + s₂
      · obtain ⟨a, b, ha, hb, hab⟩ := hv₂ ⟨i.val - s₁, by omega⟩
        refine ⟨a, b, lift₂ (by dsimp only; omega) ha, lift₂ (by dsimp only; omega) hb, ?_⟩
        dsimp only [v]
        rw [dif_neg h₁, dif_pos h₂]
        exact hab
      · refine ⟨p, q, lift₁ (by omega) hp₁, lift₂ (by omega) hq₂, ?_⟩
        dsimp only [v]
        rw [dif_neg h₁, dif_neg h₂]
        exact hop

private lemma computes_mono {F σ : Type*} [Field F] {s₁ s₂ : ℕ} {p : MvPolynomial σ F}
    (hle : s₁ ≤ s₂) (hp : Computes s₁ p) : Computes s₂ p := by
  obtain ⟨v₁, hp₁, hv₁⟩ := hp
  let v : Fin s₂ → MvPolynomial σ F := fun i =>
    if h : i.val < s₁ then v₁ ⟨i.val, h⟩ else (0 : MvPolynomial σ F)
  have lift : ∀ {k k' : ℕ} {x : MvPolynomial σ F}, k ≤ k' →
      ((∃ j : σ, MvPolynomial.X j = x) ∨ (∃ a : F, MvPolynomial.C a = x) ∨
        ∃ j : Fin s₁, j.val < k ∧ v₁ j = x) →
      ((∃ j : σ, MvPolynomial.X j = x) ∨ (∃ a : F, MvPolynomial.C a = x) ∨
        ∃ j : Fin s₂, j.val < k' ∧ v j = x) := by
    intro k k' x hk hx
    rcases hx with h | h | ⟨j, hj, rfl⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr ⟨⟨j.val, by have := j.isLt; omega⟩, lt_of_lt_of_le hj hk, ?_⟩)
      dsimp only [v]
      rw [dif_pos j.isLt]
  refine ⟨v, lift hle hp₁, fun i => ?_⟩
  by_cases h : i.val < s₁
  · obtain ⟨a, b, ha, hb, hab⟩ := hv₁ ⟨i.val, h⟩
    refine ⟨a, b, lift le_rfl ha, lift le_rfl hb, ?_⟩
    dsimp only [v]
    rw [dif_pos h]
    exact hab
  · refine ⟨0, 0, Or.inr (Or.inl ⟨0, map_zero _⟩), Or.inr (Or.inl ⟨0, map_zero _⟩), Or.inl ?_⟩
    dsimp only [v]
    rw [dif_neg h, add_zero]

private lemma computes_fin_prod {F σ : Type*} [Field F] :
    ∀ (n : ℕ) (f : Fin n → MvPolynomial σ F),
      (∀ k, Computes 4 (f k)) → Computes (5 * n) (∏ k : Fin n, f k)
  | 0, _, _ => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_zero]
    simpa only [map_one] using computes_C (F := F) (σ := σ) 1
  | n + 1, f, hf => by
    rw [Fin.prod_univ_castSucc]
    have ih := computes_fin_prod n (fun k => f k.castSucc) (fun k => hf k.castSucc)
    have hmul := computes_op ih (hf (Fin.last n)) (Or.inr (Or.inr rfl))
    have heq : 5 * n + 4 + 1 = 5 * (n + 1) := by omega
    rwa [heq] at hmul

private noncomputable def factor (K : Type) [Field K] (n : ℕ) (k : Fin n) :
    MvPolynomial ((Fin n × Bool) ⊕ Fin (Nat.sqrt n)) K :=
  let m := Nat.sqrt n
  if hk : k.val < m * m then
    MvPolynomial.X (Sum.inl (k, false)) +
      MvPolynomial.X (Sum.inl (k, true)) *
        (1 - MvPolynomial.X (Sum.inr ⟨k.val / m, Nat.div_lt_of_lt_mul hk⟩) *
             MvPolynomial.X (Sum.inr ⟨k.val % m, Nat.mod_lt k.val
               (Nat.pos_of_ne_zero fun hm => by simp [hm] at hk)⟩))
  else
    MvPolynomial.X (Sum.inl (k, false)) + MvPolynomial.X (Sum.inl (k, true))

private lemma computes_factor (K : Type) [Field K] (n : ℕ) (k : Fin n) :
    Computes 4 (factor K n k) := by
  dsimp only [factor]
  split_ifs with hk
  · have h1 := computes_op
      (computes_X (F := K) (σ := (Fin n × Bool) ⊕ Fin (Nat.sqrt n))
        (Sum.inr ⟨k.val / Nat.sqrt n, Nat.div_lt_of_lt_mul hk⟩))
      (computes_X (F := K) (σ := (Fin n × Bool) ⊕ Fin (Nat.sqrt n))
        (Sum.inr ⟨k.val % Nat.sqrt n, Nat.mod_lt k.val
          (Nat.pos_of_ne_zero fun hm => by simp [hm] at hk)⟩))
      (Or.inr (Or.inr rfl))
    have h2 : Computes 2 (1 - MvPolynomial.X (Sum.inr ⟨k.val / Nat.sqrt n, Nat.div_lt_of_lt_mul hk⟩) *
        MvPolynomial.X (Sum.inr ⟨k.val % Nat.sqrt n, Nat.mod_lt k.val
          (Nat.pos_of_ne_zero fun hm => by simp [hm] at hk)⟩) :
        MvPolynomial ((Fin n × Bool) ⊕ Fin (Nat.sqrt n)) K) :=
      computes_op
        (by simpa only [map_one] using
          computes_C (F := K) (σ := (Fin n × Bool) ⊕ Fin (Nat.sqrt n)) 1)
        h1 (Or.inr (Or.inl rfl))
    have h3 := computes_op
      (computes_X (F := K) (σ := (Fin n × Bool) ⊕ Fin (Nat.sqrt n)) (Sum.inl (k, true)))
      h2 (Or.inr (Or.inr rfl))
    exact computes_op
      (computes_X (F := K) (σ := (Fin n × Bool) ⊕ Fin (Nat.sqrt n)) (Sum.inl (k, false)))
      h3 (Or.inl rfl)
  · exact computes_mono (by omega)
      (computes_op
        (computes_X (F := K) (σ := (Fin n × Bool) ⊕ Fin (Nat.sqrt n)) (Sum.inl (k, false)))
        (computes_X (F := K) (σ := (Fin n × Bool) ⊕ Fin (Nat.sqrt n)) (Sum.inl (k, true)))
        (Or.inl rfl))

private lemma totalDegree_factor_le (K : Type) [Field K] (n : ℕ) (k : Fin n) :
    (factor K n k).totalDegree ≤ 3 := by
  dsimp only [factor]
  split_ifs with hk
  · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · rw [MvPolynomial.totalDegree_X]; omega
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have hX1 : (MvPolynomial.X (Sum.inl (k, true)) :
          MvPolynomial ((Fin n × Bool) ⊕ Fin (Nat.sqrt n)) K).totalDegree = 1 :=
        MvPolynomial.totalDegree_X _
      have hsub : (1 - MvPolynomial.X
          (Sum.inr ⟨k.val / Nat.sqrt n, Nat.div_lt_of_lt_mul hk⟩) *
          MvPolynomial.X (Sum.inr ⟨k.val % Nat.sqrt n, Nat.mod_lt k.val
            (Nat.pos_of_ne_zero fun hm => by simp [hm] at hk)⟩) :
          MvPolynomial ((Fin n × Bool) ⊕ Fin (Nat.sqrt n)) K).totalDegree ≤ 2 := by
        refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
        · rw [MvPolynomial.totalDegree_one]; omega
        · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]
      omega
  · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · rw [MvPolynomial.totalDegree_X]; omega
    · rw [MvPolynomial.totalDegree_X]; omega

private lemma eval_factor (K : Type) [Field K] (n : ℕ) (y : Fin (Nat.sqrt n) → Bool) (k : Fin n) :
    let m := Nat.sqrt n
    let ok : Prop := ∀ hk : k.val < m * m,
      ¬ (y ⟨k.val / m, Nat.div_lt_of_lt_mul hk⟩ = true ∧
         y ⟨k.val % m, Nat.mod_lt k.val
           (Nat.pos_of_ne_zero fun hm => by simp [hm] at hk)⟩ = true)
    MvPolynomial.eval₂Hom MvPolynomial.C
        (Sum.elim MvPolynomial.X (fun i => MvPolynomial.C (if y i then (1 : K) else 0)))
        (factor K n k) =
      ∑ b : Bool, MvPolynomial.C (if b = true ∧ ¬ ok then (0 : K) else 1) * MvPolynomial.X (k, b) := by
  intro m ok
  have hsum : (∑ b : Bool, MvPolynomial.C (if b = true ∧ ¬ ok then (0 : K) else 1) *
      MvPolynomial.X (k, b)) =
      MvPolynomial.C (if ¬ ok then (0 : K) else 1) * MvPolynomial.X (k, true) +
      MvPolynomial.X (k, false) := by
    rw [show (Finset.univ : Finset Bool) = {true, false} by decide, Finset.sum_pair (by decide)]
    simp
  rw [hsum]
  dsimp only [factor]
  by_cases hk : k.val < m * m
  · rw [dif_pos hk]
    simp only [map_add, map_mul, map_sub, map_one, MvPolynomial.eval₂Hom_X', Sum.elim_inl,
      Sum.elim_inr]
    cases ha : y ⟨k.val / m, Nat.div_lt_of_lt_mul hk⟩ <;>
    cases hb : y ⟨k.val % m, Nat.mod_lt k.val (Nat.pos_of_ne_zero fun hm => by simp [hm] at hk)⟩
    · have hok : ok := fun _ h => by simp [ha] at h
      simp [hok, add_comm]
    · have hok : ok := fun _ h => by simp [ha] at h
      simp [hok, add_comm]
    · have hok : ok := fun _ h => by simp [hb] at h
      simp [hok, add_comm]
    · have hnok : ¬ ok := fun h => h hk ⟨ha, hb⟩
      simp [hnok]
  · rw [dif_neg hk]
    have hok : ok := fun h => absurd h hk
    simp [hok, add_comm]

end OMA.VPVNPIndepSetH1

open OMA.S_wpc_vp_vs_vnp OMA.VPVNPIndepSetH1 in
open scoped Classical in
theorem OMA.solution : OMA.R_wpc_vp_vs_vnp_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro K _
  dsimp only
  let u : (n : ℕ) → (Fin n → Bool) → ℕ := fun n x =>
    let m := Nat.sqrt n
    (Finset.univ.filter fun y : Fin m → Bool =>
      ∀ k : Fin n, ∀ hk : k.val < m * m, x k = true →
        ¬ (y ⟨k.val / m, Nat.div_lt_of_lt_mul hk⟩ = true ∧
           y ⟨k.val % m, Nat.mod_lt k.val
             (Nat.pos_of_ne_zero fun hm => by simp [hm] at hk)⟩ = true)).card
  let p : Family K (fun n => Fin n × Bool) := fun n =>
    ∑ x : Fin n → Bool, MvPolynomial.C (u n x : K) * ∏ i, MvPolynomial.X (i, x i)
  let g : Family K (fun n => (Fin n × Bool) ⊕ Fin (Nat.sqrt n)) := fun n =>
    ∏ k : Fin n, factor K n k
  have hp_card : PolynomiallyBounded (fun n => Fintype.card (Fin n × Bool)) :=
    ⟨2, 1, 0, fun n _ => by
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, pow_one]
      omega⟩
  have hp_deg : PolynomiallyBounded (fun n => (p n).totalDegree) := by
    refine ⟨1, 1, 0, fun n _ => ?_⟩
    simp only [one_mul, pow_one]
    refine MvPolynomial.totalDegree_finsetSum_le fun x _ => ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    exact le_of_eq <| by
      calc ∑ i : Fin n, (MvPolynomial.X (i, x i) : MvPolynomial (Fin n × Bool) K).totalDegree
          = ∑ _i : Fin n, 1 := Finset.sum_congr rfl fun i _ => MvPolynomial.totalDegree_X _
        _ = n := by simp
  have hg_wcard : PolynomiallyBounded (fun n => Fintype.card (Fin (Nat.sqrt n))) :=
    ⟨1, 1, 0, fun n _ => by simpa [Fintype.card_fin] using Nat.sqrt_le_self n⟩
  have hg_card : PolynomiallyBounded (fun n => Fintype.card ((Fin n × Bool) ⊕ Fin (Nat.sqrt n))) :=
    ⟨3, 1, 0, fun n _ => by
      have hsq := Nat.sqrt_le_self n
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, pow_one]
      omega⟩
  have hg_deg : PolynomiallyBounded (fun n => (g n).totalDegree) := by
    refine ⟨3, 1, 0, fun n _ => ?_⟩
    simp only [pow_one]
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc ∑ k : Fin n, (factor K n k).totalDegree
        ≤ ∑ _k : Fin n, 3 := Finset.sum_le_sum fun k _ => totalDegree_factor_le K n k
      _ = 3 * n := by simp [mul_comm]
  refine ⟨⟨hp_card, hp_deg⟩, fun n => Fin (Nat.sqrt n), fun _ => inferInstance, g,
    hg_wcard, ⟨⟨hg_card, hg_deg⟩, fun n => 5 * n, ⟨5, 1, 0, fun n _ => by simp⟩,
      fun n => computes_fin_prod n (factor K n) (computes_factor K n)⟩, fun n => ?_⟩
  let m := Nat.sqrt n
  let P (x : Fin n → Bool) (y : Fin m → Bool) : Prop :=
    ∀ k : Fin n, ∀ hk : k.val < m * m, x k = true →
      ¬ (y ⟨k.val / m, Nat.div_lt_of_lt_mul hk⟩ = true ∧
         y ⟨k.val % m, Nat.mod_lt k.val
           (Nat.pos_of_ne_zero fun hm => by simp [hm] at hk)⟩ = true)
  have heval : ∀ y : Fin m → Bool,
      MvPolynomial.eval₂Hom MvPolynomial.C
          (Sum.elim MvPolynomial.X (fun i => MvPolynomial.C (if y i then (1 : K) else 0))) (g n) =
        ∑ x : Fin n → Bool,
          MvPolynomial.C (if P x y then (1 : K) else 0) * ∏ k : Fin n, MvPolynomial.X (k, x k) := by
    intro y
    change MvPolynomial.eval₂Hom MvPolynomial.C
      (Sum.elim MvPolynomial.X (fun i => MvPolynomial.C (if y i then (1 : K) else 0)))
      (∏ k : Fin n, factor K n k) = _
    rw [map_prod]
    rw [Finset.prod_congr rfl fun k _ => eval_factor K n y k]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.prod_mul_distrib, ← map_prod]
    congr 2
    by_cases hP : P x y
    · rw [if_pos hP]
      refine Finset.prod_eq_one fun k _ => ?_
      rw [if_neg]
      rintro ⟨hxk, hnok⟩
      exact hnok fun hk => hP k hk hxk
    · rw [if_neg hP]
      have hex : ∃ k : Fin n, x k = true ∧
          ¬ (∀ hk : k.val < m * m,
            ¬ (y ⟨k.val / m, Nat.div_lt_of_lt_mul hk⟩ = true ∧
               y ⟨k.val % m, Nat.mod_lt k.val
                 (Nat.pos_of_ne_zero fun hm => by simp [hm] at hk)⟩ = true)) := by
        by_contra hall
        apply hP
        intro k hk hxk
        have h' : ∀ hk' : k.val < m * m,
            ¬ (y ⟨k.val / m, Nat.div_lt_of_lt_mul hk'⟩ = true ∧
               y ⟨k.val % m, Nat.mod_lt k.val
                 (Nat.pos_of_ne_zero fun hm => by simp [hm] at hk')⟩ = true) := by
          by_contra hbad
          exact hall ⟨k, hxk, hbad⟩
        exact h' hk
      obtain ⟨k₀, hxk₀, hnok₀⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ k₀) (if_pos ⟨hxk₀, hnok₀⟩)
  rw [Finset.sum_congr rfl fun y _ => heval y]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_mul, ← map_sum]
  congr 1
  congr 1
  dsimp only [u, P]
  rw [Finset.sum_boole]
  congr 2
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact Iff.rfl
