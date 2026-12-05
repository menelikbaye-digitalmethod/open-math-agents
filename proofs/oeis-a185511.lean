import OMAStatements.S_oeis_a185511
import Mathlib

open OMA.S_oeis_a185511

private lemma T_pos {n k : ℕ} (hn : 1 ≤ n) : 1 ≤ T n k := by
  unfold T
  omega

private lemma T_bounds {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (n + k - 1) * (n + k - 2) / 2 < T n k ∧
    T n k ≤ (n + k) * (n + k - 1) / 2 := by
  unfold T
  have heven : 2 ∣ (n + k - 1) * (n + k - 2) := by
    rcases Nat.even_or_odd (n + k - 1) with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact ⟨r * (n + k - 2), by rw [hr]; ring⟩
    · have h2 : n + k - 2 = 2 * r := by omega
      exact ⟨(n + k - 1) * r, by rw [h2]; ring⟩
  have heven2 : 2 ∣ (n + k) * (n + k - 1) := by
    rcases Nat.even_or_odd (n + k) with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact ⟨r * (n + k - 1), by rw [hr]; ring⟩
    · have h2 : n + k - 1 = 2 * r := by omega
      exact ⟨(n + k) * r, by rw [h2]; ring⟩
  rcases heven with ⟨q1, hq1⟩
  rcases heven2 with ⟨q2, hq2⟩
  have hdiff : (n + k) * (n + k - 1) = (n + k - 1) * (n + k - 2) + 2 * (n + k - 1) := by
    zify [show 1 ≤ n + k by omega, show 2 ≤ n + k by omega]
    ring
  constructor
  · omega
  · have hq : q2 = q1 + (n + k - 1) := by omega
    have hd1 : (n + k - 1) * (n + k - 2) / 2 = q1 := by rw [hq1]; omega
    have hd2 : (n + k) * (n + k - 1) / 2 = q2 := by rw [hq2]; omega
    omega

private lemma T_inj {n₁ k₁ n₂ k₂ : ℕ} (hn₁ : 1 ≤ n₁) (hk₁ : 1 ≤ k₁)
    (hn₂ : 1 ≤ n₂) (hk₂ : 1 ≤ k₂) (h : T n₁ k₁ = T n₂ k₂) : n₁ = n₂ ∧ k₁ = k₂ := by
  have hd_eq : n₁ + k₁ = n₂ + k₂ := by
    have hlt_imp : ∀ a₁ b₁ a₂ b₂ : ℕ, 1 ≤ a₁ → 1 ≤ b₁ → 1 ≤ a₂ → 1 ≤ b₂ →
        a₁ + b₁ < a₂ + b₂ → T a₁ b₁ < T a₂ b₂ := by
      intro a₁ b₁ a₂ b₂ ha₁ hb₁ ha₂ hb₂ hlt
      have hbnd1 := (T_bounds ha₁ hb₁).2
      have hbnd2 := (T_bounds ha₂ hb₂).1
      have hmono : (a₁ + b₁) * (a₁ + b₁ - 1) / 2 ≤ (a₂ + b₂ - 1) * (a₂ + b₂ - 2) / 2 := by
        apply Nat.div_le_div_right
        have h1 : a₁ + b₁ ≤ a₂ + b₂ - 1 := by omega
        have h2 : a₁ + b₁ - 1 ≤ a₂ + b₂ - 2 := by omega
        exact Nat.mul_le_mul h1 h2
      omega
    rcases lt_trichotomy (n₁ + k₁) (n₂ + k₂) with hlt | heq | hgt
    · exact absurd h (hlt_imp n₁ k₁ n₂ k₂ hn₁ hk₁ hn₂ hk₂ hlt).ne
    · exact heq
    · exact absurd h.symm (hlt_imp n₂ k₂ n₁ k₁ hn₂ hk₂ hn₁ hk₁ hgt).ne
  unfold T at h
  rw [hd_eq] at h
  have hn : n₁ = n₂ := by omega
  exact ⟨hn, by omega⟩

private lemma T_surj : ∀ i : ℕ, 1 ≤ i → ∃ n k : ℕ, 1 ≤ n ∧ 1 ≤ k ∧ T n k = i := by
  intro i
  induction i with
  | zero => intro h; omega
  | succ i ih =>
    intro _
    by_cases hi : i = 0
    · subst hi
      exact ⟨1, 1, le_rfl, le_rfl, by decide⟩
    · obtain ⟨n, k, hn, hk, hT⟩ := ih (by omega)
      by_cases hk1 : k = 1
      · refine ⟨1, n + 1, le_rfl, by omega, ?_⟩
        rw [← hT, hk1]
        unfold T
        have heven : 2 ∣ (n + 1 - 1) * (n + 1 - 2) := by
          rcases Nat.even_or_odd (n + 1 - 1) with ⟨r, hr⟩ | ⟨r, hr⟩
          · exact ⟨r * (n + 1 - 2), by rw [hr]; ring⟩
          · have h2 : n + 1 - 2 = 2 * r := by omega
            exact ⟨(n + 1 - 1) * r, by rw [h2]; ring⟩
        have heven2 : 2 ∣ (1 + (n + 1) - 1) * (1 + (n + 1) - 2) := by
          rcases Nat.even_or_odd (1 + (n + 1) - 1) with ⟨r, hr⟩ | ⟨r, hr⟩
          · exact ⟨r * (1 + (n + 1) - 2), by rw [hr]; ring⟩
          · have h2 : 1 + (n + 1) - 2 = 2 * r := by omega
            exact ⟨(1 + (n + 1) - 1) * r, by rw [h2]; ring⟩
        rcases heven with ⟨q1, hq1⟩
        rcases heven2 with ⟨q2, hq2⟩
        have hdiff : (1 + (n + 1) - 1) * (1 + (n + 1) - 2) =
            (n + 1 - 1) * (n + 1 - 2) + 2 * n := by
          have h1 : 1 + (n + 1) - 1 = n + 1 := by omega
          have h2 : 1 + (n + 1) - 2 = n := by omega
          have h3 : n + 1 - 1 = n := by omega
          have h4 : n + 1 - 2 = n - 1 := by omega
          rw [h1, h2, h3, h4]
          zify [hn]
          ring
        have hd1 : (n + 1 - 1) * (n + 1 - 2) / 2 = q1 := by rw [hq1]; omega
        have hd2 : (1 + (n + 1) - 1) * (1 + (n + 1) - 2) / 2 = q2 := by rw [hq2]; omega
        omega
      · refine ⟨n + 1, k - 1, by omega, by omega, ?_⟩
        rw [← hT]
        unfold T
        have hsum : n + 1 + (k - 1) = n + k := by omega
        rw [hsum]
        omega

private lemma prime_pos (m : ℕ) : 1 ≤ prime m := by
  have hp : (prime m).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (m - 1)
  exact le_trans (by norm_num) hp.two_le

private lemma S_infinite (hconj : A185510Conjecture) {n : ℕ} (hn : 1 ≤ n) :
    (S n).Infinite := by
  have hinf := hconj n hn
  let f : ℕ → ℕ := fun k => Nat.count Nat.Prime (T n k) + 1
  have hmaps : Set.MapsTo f {k : ℕ | 1 ≤ k ∧ (T n k).Prime} (S n) := by
    intro k ⟨hk, hpr⟩
    refine ⟨by dsimp only [f]; omega, k, hk, ?_⟩
    unfold prime f
    simp only [Nat.add_sub_cancel]
    exact (Nat.nth_count hpr).symm
  have hinj : Set.InjOn f {k : ℕ | 1 ≤ k ∧ (T n k).Prime} := by
    intro k₁ ⟨hk₁, hpr₁⟩ k₂ ⟨hk₂, hpr₂⟩ hfeq
    have hc : Nat.count Nat.Prime (T n k₁) = Nat.count Nat.Prime (T n k₂) := by
      dsimp only [f] at hfeq; omega
    have hT : T n k₁ = T n k₂ := by
      rw [← Nat.nth_count hpr₁, ← Nat.nth_count hpr₂, hc]
    exact (T_inj hn hk₁ hn hk₂ hT).2
  exact (hinf.image hinj).mono (Set.image_subset_iff.mpr hmaps)

theorem OMA.solution : type_of% @OMA.S_oeis_a185511.main := by
  intro hconj a ha
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨n, k, hn, hk, rfl⟩ := T_surj i hi
    rw [ha n k hn hk]
    have hmem : U n k ∈ S n := Nat.nth_mem_of_infinite (S_infinite hconj hn) (k - 1)
    exact hmem.1
  · intro i₁ hi₁ i₂ hi₂ heq
    obtain ⟨n₁, k₁, hn₁, hk₁, rfl⟩ := T_surj i₁ hi₁
    obtain ⟨n₂, k₂, hn₂, hk₂, rfl⟩ := T_surj i₂ hi₂
    rw [ha n₁ k₁ hn₁ hk₁, ha n₂ k₂ hn₂ hk₂] at heq
    have hmem₁ : U n₁ k₁ ∈ S n₁ := Nat.nth_mem_of_infinite (S_infinite hconj hn₁) (k₁ - 1)
    have hmem₂ : U n₂ k₂ ∈ S n₂ := Nat.nth_mem_of_infinite (S_infinite hconj hn₂) (k₂ - 1)
    rw [← heq] at hmem₂
    obtain ⟨j₁, hj₁, hT₁⟩ := hmem₁.2
    obtain ⟨j₂, hj₂, hT₂⟩ := hmem₂.2
    have hn_eq : n₁ = n₂ := (T_inj hn₁ hj₁ hn₂ hj₂ (hT₁.trans hT₂.symm)).1
    subst hn_eq
    have hk_sub : k₁ - 1 = k₂ - 1 :=
      (Nat.nth_strictMono (S_infinite hconj hn₁)).injective heq
    have hk_eq : k₁ = k₂ := by omega
    rw [hk_eq]
  · intro m hm
    obtain ⟨n, j, hn, hj, hT⟩ := T_surj (prime m) (prime_pos m)
    have hmS : m ∈ S n := ⟨hm, j, hj, hT⟩
    let k : ℕ := Nat.count (fun x => x ∈ S n) m + 1
    have hk : 1 ≤ k := by omega
    refine ⟨T n k, T_pos hn, ?_⟩
    rw [ha n k hn hk]
    unfold U k
    simp only [Nat.add_sub_cancel]
    exact Nat.nth_count hmS
