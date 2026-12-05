import OMAReductions.R_oeis_a329450_R1
import Mathlib

/-!
# Surjectivity of the greedy non-prime-sum sequence (OEIS A329450, H2)

We prove `OMA.R_oeis_a329450_R1.H2`: `Function.Surjective a`.

1. By CRT mod 6, at each step `n` there is an admissible extension `≤ 6 * n + 12`, so `a` is
   injective and satisfies `a n ≤ 6 * n + 12` for all `n`.
2. If some `m` never appears in the range of `a`, then for all sufficiently large `n` (after all
   finitely many indices with `a j ≤ m`), `m` is blocked by the prime condition, meaning at least
   one of `a (n - 2) + m` or `a (n - 1) + m` is prime.
3. By injectivity of `a`, for every `M` there are at least `M` distinct primes `< 12 * M + C`.
4. Using `Nat.Primes.not_summable_one_div` and `1 - 1/p ≤ exp (-1/p)`, there exists a squarefree
   product `Q` of primes with `16 * φ(Q) < Q`. Every prime `p > Q` is coprime to `Q`, so the
   number of primes `< 13 * t * Q` is at most `Q + 13 * t * φ(Q) < Q + (13/16) * t * Q`, which is
   strictly less than `t * Q` for `t = 6`, contradicting step 3.
-/

open OMA.S_oeis_a329450

namespace A329450H2Proof

private lemma exists_residue (a b : ℕ) :
    ∃ r < 6, r % 2 = a % 2 ∧ (b + r) % 3 = 0 := by
  have ha : a % 2 < 2 := Nat.mod_lt a (by omega)
  have hb : b % 3 < 3 := Nat.mod_lt b (by omega)
  rcases (show a % 2 = 0 ∨ a % 2 = 1 by omega) with ha0 | ha1 <;>
    rcases (show b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 by omega) with hb0 | hb1 | hb2
  · exact ⟨0, by omega, by omega, by omega⟩
  · exact ⟨2, by omega, by omega, by omega⟩
  · exact ⟨4, by omega, by omega, by omega⟩
  · exact ⟨3, by omega, by omega, by omega⟩
  · exact ⟨5, by omega, by omega, by omega⟩
  · exact ⟨1, by omega, by omega, by omega⟩

private lemma extend_exists (L : List ℕ) :
    ∃ k ≤ 6 * L.length + 12,
      k ∉ L ∧ ∀ x ∈ L.drop (L.length - 2), ¬ (x + k).Prime := by
  let tail := L.drop (L.length - 2)
  have htlen : tail.length ≤ 2 := by
    simp only [tail, List.length_drop]
    omega
  let x0 := tail.getD 0 0
  let x1 := tail.getD 1 0
  obtain ⟨r, hr6, hr2, hr3⟩ := exists_residue x0 x1
  let f : ℕ → ℕ := fun t => 6 * (t + 1) + r
  have hfinj : Function.Injective f := fun t1 t2 h => by dsimp only [f] at h; omega
  let img := (Finset.range (L.length + 1)).image f
  have hcard_img : img.card = L.length + 1 := by
    rw [Finset.card_image_of_injective _ hfinj, Finset.card_range]
  have hcard_L : L.toFinset.card ≤ L.length := List.toFinset_card_le L
  have hnot_sub : ¬ img ⊆ L.toFinset := by
    intro hsub
    have := Finset.card_le_card hsub
    omega
  rw [Finset.not_subset] at hnot_sub
  rcases hnot_sub with ⟨k, hk_img, hk_not⟩
  rw [Finset.mem_image] at hk_img
  rcases hk_img with ⟨t, ht, rfl⟩
  rw [Finset.mem_range] at ht
  rw [List.mem_toFinset] at hk_not
  refine ⟨f t, by dsimp only [f]; omega, hk_not, ?_⟩
  intro x hx
  change x ∈ tail at hx
  have hmem : x = x0 ∨ x = x1 := by
    cases htail : tail with
    | nil => simp [htail] at hx
    | cons a u =>
      cases u with
      | nil =>
        simp only [htail, List.mem_singleton] at hx
        left; simp [x0, htail, hx]
      | cons b v =>
        cases v with
        | nil =>
          simp only [htail, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · left; simp [x0, htail]
          · right; simp [x1, htail]
        | cons _ _ =>
          rw [htail] at htlen
          simp at htlen
  rcases hmem with rfl | rfl
  · intro hp
    have hdvd : 2 ∣ x0 + f t := by dsimp only [f]; omega
    have hgt : 2 < x0 + f t := by dsimp only [f]; omega
    have h2 : x0 + f t = 2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 hdvd |>.symm
    omega
  · intro hp
    have hdvd : 3 ∣ x1 + f t := by dsimp only [f]; omega
    have hgt : 3 < x1 + f t := by dsimp only [f]; omega
    have h3 : x1 + f t = 3 := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).1 hdvd |>.symm
    omega

private lemma pre_length (n : ℕ) : (pre n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pre, ih]

private lemma a_eq_sInf (n : ℕ) :
    a n = sInf {k : ℕ | k ∉ pre n ∧ ∀ x ∈ (pre n).drop (n - 2), ¬ (x + k).Prime} := by
  simp [a, pre]

private lemma a_spec (n : ℕ) :
    a n ∉ pre n ∧ (∀ x ∈ (pre n).drop (n - 2), ¬ (x + a n).Prime) ∧ a n ≤ 6 * n + 12 := by
  rw [a_eq_sInf]
  obtain ⟨k, hkle, hk1, hk2⟩ := extend_exists (pre n)
  rw [pre_length] at hkle hk2
  have hmem : k ∈ {k : ℕ | k ∉ pre n ∧ ∀ x ∈ (pre n).drop (n - 2), ¬ (x + k).Prime} :=
    ⟨hk1, hk2⟩
  have hs := Nat.sInf_mem ⟨k, hmem⟩
  exact ⟨hs.1, hs.2, le_trans (Nat.sInf_le hmem) hkle⟩

private lemma mem_pre_of_lt {i n : ℕ} (h : i < n) : a i ∈ pre n := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [pre, List.mem_append, List.mem_singleton]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with hlt | rfl
    · exact Or.inl (ih hlt)
    · exact Or.inr (a_eq_sInf i)

private lemma mem_pre_iff {n x : ℕ} : x ∈ pre n ↔ ∃ i < n, a i = x := by
  induction n with
  | zero => simp [pre]
  | succ n ih =>
    simp only [pre, List.mem_append, List.mem_singleton, ih]
    constructor
    · rintro (⟨i, hi, rfl⟩ | rfl)
      · exact ⟨i, by omega, rfl⟩
      · exact ⟨n, by omega, a_eq_sInf n⟩
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
      · exact Or.inl ⟨i, hlt, rfl⟩
      · exact Or.inr (a_eq_sInf i)

private lemma a_injective : Function.Injective a := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exfalso
    have hmem : a i ∈ pre j := mem_pre_of_lt hlt
    rw [hij] at hmem
    exact (a_spec j).1 hmem
  · rfl
  · exfalso
    have hmem : a j ∈ pre i := mem_pre_of_lt hgt
    rw [← hij] at hmem
    exact (a_spec i).1 hmem

private lemma drop_two_eq (n : ℕ) :
    (pre (n + 2)).drop n = [a n, a (n + 1)] := by
  have h1 : pre (n + 2) = pre n ++ [a n, a (n + 1)] := by
    simp [pre, a_eq_sInf, List.append_assoc]
  rw [h1, List.drop_append_of_le_length (by rw [pre_length]),
    List.drop_eq_nil_of_le (by rw [pre_length]), List.nil_append]

private lemma totient_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Nat.totient (∏ p ∈ S, p) = ∏ p ∈ S, (p - 1) := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert p s hp ih =>
    have hp_prime : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hp, Finset.prod_insert hp]
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      exact (Nat.coprime_primes hp_prime (hs_prime q hq)).2 (fun h => hp (h ▸ hq))
    rw [Nat.totient_mul hcop, Nat.totient_prime hp_prime, ih hs_prime]

private lemma exists_small_totient_ratio :
    ∃ Q : ℕ, 0 < Q ∧ 16 * Nat.totient Q < Q := by
  have hnot := Nat.Primes.not_summable_one_div
  have hunb : ∃ T : Finset Nat.Primes, (4 : ℝ) < ∑ p ∈ T, (1 : ℝ) / (p : ℝ) := by
    by_contra h
    push Not at h
    apply hnot
    exact summable_of_sum_le (fun p => by positivity) h
  obtain ⟨T, hT⟩ := hunb
  let S : Finset ℕ := T.image (fun p : Nat.Primes => (p : ℕ))
  have hS_prime : ∀ p ∈ S, p.Prime := by
    intro p hp
    rcases Finset.mem_image.1 hp with ⟨q, _, rfl⟩
    exact q.prop
  have hsumS : (4 : ℝ) < ∑ p ∈ S, (1 : ℝ) / (p : ℝ) := by
    have hinj : Set.InjOn (fun p : Nat.Primes => (p : ℕ)) T :=
      fun _ _ _ _ h => Subtype.ext h
    rw [Finset.sum_image hinj]
    exact hT
  let Q : ℕ := ∏ p ∈ S, p
  have hQpos : 0 < Q := Finset.prod_pos fun p hp => (hS_prime p hp).pos
  refine ⟨Q, hQpos, ?_⟩
  have hphi : Nat.totient Q = ∏ p ∈ S, (p - 1) := totient_prod_primes S hS_prime
  have hratio : (Nat.totient Q : ℝ) / (Q : ℝ) = ∏ p ∈ S, (1 - (1 : ℝ) / (p : ℝ)) := by
    rw [hphi]
    simp only [Q, Nat.cast_prod, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp1 : 1 ≤ p := (hS_prime p hp).one_le
    have hpne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (ne_of_gt (hS_prime p hp).pos)
    rw [Nat.cast_sub hp1, Nat.cast_one, sub_div, div_self hpne]
  have hprod_le : ∏ p ∈ S, (1 - (1 : ℝ) / (p : ℝ)) ≤ Real.exp (-(∑ p ∈ S, (1 : ℝ) / (p : ℝ))) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_le_prod (fun p hp => ?_) (fun p _ => ?_)
    · have hp1 : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.2 (hS_prime p hp).one_le
      have hle : (1 : ℝ) / (p : ℝ) ≤ 1 := div_le_one_of_le₀ hp1 (by positivity)
      linarith
    · linarith [Real.add_one_le_exp (-((1 : ℝ) / (p : ℝ)))]
  have hexp4 : (16 : ℝ) ≤ Real.exp 4 := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h4]
    nlinarith [sq_nonneg (Real.exp 1 - 2)]
  have hexp_lt : Real.exp (-(∑ p ∈ S, (1 : ℝ) / (p : ℝ))) < 1 / 16 := by
    have hneg : -(∑ p ∈ S, (1 : ℝ) / (p : ℝ)) < -4 := by linarith
    have h1 : Real.exp (-(∑ p ∈ S, (1 : ℝ) / (p : ℝ))) < Real.exp (-4) := Real.exp_lt_exp.2 hneg
    rw [Real.exp_neg 4] at h1
    have h2 : (Real.exp 4)⁻¹ ≤ (16 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hexp4
    linarith
  have hltR : (Nat.totient Q : ℝ) / (Q : ℝ) < 1 / 16 := by linarith
  have hQposR : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.2 hQpos
  rw [div_lt_div_iff₀ hQposR (by norm_num)] at hltR
  exact_mod_cast (show (16 : ℝ) * (Nat.totient Q : ℝ) < (Q : ℝ) by linarith)

private lemma card_coprime_range_mul (Q t : ℕ) (hQ : 0 < Q) :
    ((Finset.range (t * Q)).filter fun x => Nat.Coprime x Q).card = t * Nat.totient Q := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.succ_mul, Finset.range_add, Finset.filter_union, Finset.card_union_of_disjoint, ih]
    · have hshift : (((Finset.range Q).map (addLeftEmbedding (t * Q))).filter
          fun x => Nat.Coprime x Q).card = Nat.totient Q := by
        rw [Finset.filter_map, Finset.card_map]
        have hcongr : (Finset.range Q).filter (fun r => Nat.Coprime (t * Q + r) Q) =
            (Finset.range Q).filter (fun r => Nat.Coprime Q r) := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro ⟨hr, hc⟩
            refine ⟨hr, ?_⟩
            rw [Nat.coprime_comm]
            simpa [Nat.coprime_add_mul_left_left] using hc
          · rintro ⟨hr, hc⟩
            refine ⟨hr, ?_⟩
            rw [Nat.coprime_comm] at hc
            simpa [Nat.coprime_add_mul_left_left] using hc
        simp only [Function.comp_def, addLeftEmbedding_apply]
        rw [hcongr]
        exact (Nat.totient_eq_card_coprime Q).symm
      rw [hshift, Nat.succ_mul]
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, addLeftEmbedding_apply] at hx1 hx2
      rcases hx2.1 with ⟨r, _, rfl⟩
      omega

private lemma card_primes_range_le (Q t : ℕ) (hQ : 0 < Q) :
    ((Finset.range (t * Q)).filter Nat.Prime).card ≤ Q + t * Nat.totient Q := by
  have hsub : (Finset.range (t * Q)).filter Nat.Prime ⊆
      Finset.range (Q + 1) ∪ (Finset.range (t * Q)).filter (fun x => Nat.Coprime x Q) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_filter]
    by_cases hle : p ≤ Q
    · exact Or.inl (by omega)
    · right
      refine ⟨hp.1, ?_⟩
      exact (hp.2.coprime_iff_not_dvd).2 fun hdvd => by
        have := Nat.le_of_dvd hQ hdvd
        omega
  have hcard1 : ((Finset.range (Q + 1)).filter Nat.Prime).card ≤ Q := by
    have h0 : (0 : ℕ) ∉ (Finset.range (Q + 1)).filter Nat.Prime := by
      simp [Nat.not_prime_zero]
    have hsub0 : (Finset.range (Q + 1)).filter Nat.Prime ⊆ (Finset.range (Q + 1)).erase 0 := by
      intro x hx
      exact Finset.mem_erase.2 ⟨fun h => h0 (h ▸ hx), (Finset.mem_filter.1 hx).1⟩
    calc ((Finset.range (Q + 1)).filter Nat.Prime).card
        ≤ ((Finset.range (Q + 1)).erase 0).card := Finset.card_le_card hsub0
      _ = Q := by rw [Finset.card_erase_of_mem (Finset.mem_range.2 (by omega)), Finset.card_range]; omega
  have hsub2 : (Finset.range (t * Q)).filter Nat.Prime ⊆
      (Finset.range (Q + 1)).filter Nat.Prime ∪
        (Finset.range (t * Q)).filter (fun x => Nat.Coprime x Q) := by
    intro p hp
    have hp' := hsub hp
    rcases Finset.mem_union.1 hp' with h1 | h2
    · exact Finset.mem_union.2 (Or.inl (Finset.mem_filter.2 ⟨h1, (Finset.mem_filter.1 hp).2⟩))
    · exact Finset.mem_union.2 (Or.inr h2)
  calc ((Finset.range (t * Q)).filter Nat.Prime).card
      ≤ ((Finset.range (Q + 1)).filter Nat.Prime ∪
          (Finset.range (t * Q)).filter (fun x => Nat.Coprime x Q)).card := Finset.card_le_card hsub2
    _ ≤ ((Finset.range (Q + 1)).filter Nat.Prime).card +
          ((Finset.range (t * Q)).filter (fun x => Nat.Coprime x Q)).card := Finset.card_union_le _ _
    _ ≤ Q + t * Nat.totient Q := by rw [card_coprime_range_mul Q t hQ]; omega

end A329450H2Proof

theorem OMA.solution : OMA.R_oeis_a329450_R1.H2 := by
  intro m
  by_contra hnot
  push Not at hnot
  have hnot_pre : ∀ n : ℕ, m ∉ pre n := by
    intro n hmem
    rcases A329450H2Proof.mem_pre_iff.1 hmem with ⟨i, _, hi⟩
    exact hnot i hi
  have hfin_le : Set.Finite {i : ℕ | a i ≤ m} := by
    have hsub : {i : ℕ | a i ≤ m} ⊆ a ⁻¹' Set.Iic m := fun _ h => h
    exact ((Set.finite_Iic m).preimage A329450H2Proof.a_injective.injOn).subset hsub
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n ≥ N, m < a n := by
    by_cases hempty : {i : ℕ | a i ≤ m} = ∅
    · refine ⟨0, fun n _ => ?_⟩
      by_contra hle
      have hmem : n ∈ {i : ℕ | a i ≤ m} := show a n ≤ m by omega
      rw [hempty] at hmem
      exact hmem
    · let S := hfin_le.toFinset
      have hSne : S.Nonempty := by
        obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 hempty
        exact ⟨x, hfin_le.mem_toFinset.2 hx⟩
      refine ⟨S.max' hSne + 1, fun n hn => ?_⟩
      by_contra hle
      have hmem : n ∈ S := hfin_le.mem_toFinset.2 (show a n ≤ m by omega)
      have := Finset.le_max' S n hmem
      omega
  have hpair_prime : ∀ n ≥ N, (a n + m).Prime ∨ (a (n + 1) + m).Prime := by
    intro n hn
    by_contra hno
    push Not at hno
    have hcond : ∀ x ∈ (pre (n + 2)).drop (n + 2 - 2), ¬ (x + m).Prime := by
      rw [show n + 2 - 2 = n by omega, A329450H2Proof.drop_two_eq n]
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hno.1
      · exact hno.2
    have hle : a (n + 2) ≤ m := by
      rw [A329450H2Proof.a_eq_sInf]
      exact Nat.sInf_le ⟨hnot_pre (n + 2), hcond⟩
    have hgt : m < a (n + 2) := hN (n + 2) (by omega)
    omega
  obtain ⟨Q, hQpos, hQphi⟩ := A329450H2Proof.exists_small_totient_ratio
  set C := 6 * N + 13 + m
  set t := C + 6
  set M := t * Q
  let pick : ℕ → ℕ := fun i =>
    if (a (N + 2 * i) + m).Prime then a (N + 2 * i) + m else a (N + 2 * i + 1) + m
  have hpick_prime : ∀ i, (pick i).Prime := by
    intro i
    dsimp only [pick]
    split_ifs with hp
    · exact hp
    · rcases hpair_prime (N + 2 * i) (by omega) with h1 | h2
      · exact absurd h1 hp
      · exact h2
  have hpick_lt : ∀ i < M, pick i < (13 * t) * Q := by
    intro i hi
    have h1 := (A329450H2Proof.a_spec (N + 2 * i)).2.2
    have h2 := (A329450H2Proof.a_spec (N + 2 * i + 1)).2.2
    have hle_M : pick i ≤ 12 * M + C := by
      dsimp only [pick]
      split_ifs <;> omega
    have hCQ : C < t * Q := by
      have : C < t := by omega
      nlinarith
    have hMdef : M = t * Q := rfl
    rw [hMdef] at hle_M
    linarith
  have hpick_inj : Function.Injective pick := by
    intro i j heq
    have hidx : ∀ k, ∃ r, (r = N + 2 * k ∨ r = N + 2 * k + 1) ∧ pick k = a r + m := by
      intro k
      dsimp only [pick]
      split_ifs
      · exact ⟨N + 2 * k, Or.inl rfl, rfl⟩
      · exact ⟨N + 2 * k + 1, Or.inr rfl, rfl⟩
    obtain ⟨ri, hri, hpi⟩ := hidx i
    obtain ⟨rj, hrj, hpj⟩ := hidx j
    rw [hpi, hpj] at heq
    have haeq : a ri = a rj := by omega
    have hreq : ri = rj := A329450H2Proof.a_injective haeq
    omega
  have hsub : (Finset.range M).image pick ⊆ (Finset.range ((13 * t) * Q)).filter Nat.Prime := by
    intro p hp
    rcases Finset.mem_image.1 hp with ⟨i, hi, rfl⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (hpick_lt i (Finset.mem_range.1 hi)), hpick_prime i⟩
  have hM_le : M ≤ Q + (13 * t) * Nat.totient Q := by
    calc M = ((Finset.range M).image pick).card := by
          rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_range]
      _ ≤ ((Finset.range ((13 * t) * Q)).filter Nat.Prime).card := Finset.card_le_card hsub
      _ ≤ Q + (13 * t) * Nat.totient Q := A329450H2Proof.card_primes_range_le Q (13 * t) hQpos
  have h16 : 16 * M ≤ 16 * Q + 13 * t * (16 * Nat.totient Q) := by linarith
  have h16' : 13 * t * (16 * Nat.totient Q) ≤ 13 * t * Q :=
    Nat.mul_le_mul_left (13 * t) (le_of_lt hQphi)
  have ht6 : 6 ≤ t := by omega
  have hMdef : M = t * Q := rfl
  rw [hMdef] at h16
  nlinarith
