import OMAStatements.S_oeis_a400361
import Mathlib

namespace OMA.A400361Proof

open Filter Topology BigOperators
open OMA.S_oeis_a400361

/-! ### Basic arithmetic definitions -/

def T (m : ℕ) : ℕ := m * (m + 1) / 2

def S1 (N : ℕ) : ℕ :=
  ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 n, Nat.gcd n k

def S2 (N : ℕ) : ℕ :=
  ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 n, Nat.gcd n (n / k)

def F (M : ℕ) : ℕ :=
  ∑ b ∈ Finset.Icc 1 M, b * T (M / b)

def S2_r0 (N : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 N, T (N / k)

def T_mdb (M d b : ℕ) : ℕ :=
  ∑ a ∈ Finset.Icc 1 ((M - b) / (d * b + 1)), ((M - a) / b - d * a)

def S2_rpos (N : ℕ) : ℕ :=
  ∑ d ∈ Finset.Icc 1 N, Nat.totient d * ∑ b ∈ Finset.Icc 1 (N / d), T_mdb (N / d) d b

/-! ### Section 1: Exact combinatorial identities -/

lemma two_mul_T (m : ℕ) : 2 * T m = m * (m + 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd

lemma T_cast_real (m : ℕ) : (T m : ℝ) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
  have h : (2 : ℝ) * (T m : ℝ) = (m : ℝ) * ((m : ℝ) + 1) := by
    exact_mod_cast two_mul_T m
  linarith

lemma sum_Icc_id (m : ℕ) : ∑ k ∈ Finset.Icc 1 m, k = T m := by
  induction m with
  | zero => simp [T]
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos m), ih]
    have h1 := two_mul_T m
    have h2 := two_mul_T (m + 1)
    nlinarith

lemma sum_a_eq_S1_sub_S2 (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, a n = (S1 N : ℤ) - (S2 N : ℤ) := by
  simp only [a, S1, S2, Finset.sum_sub_distrib, Nat.cast_sum]

lemma S1_eq_sum_totient (N : ℕ) :
    S1 N = ∑ d ∈ Finset.Icc 1 N, Nat.totient d * T (N / d) := by
  unfold S1
  have h1 : ∀ n ∈ Finset.Icc 1 N, ∀ k ∈ Finset.Icc 1 n,
      Nat.gcd n k = ∑ d ∈ Finset.Icc 1 N, if d ∣ n ∧ d ∣ k then Nat.totient d else 0 := by
    intro n hn k hk
    rw [Finset.mem_Icc] at hn hk
    rw [← Nat.sum_totient (Nat.gcd n k), ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨hdn, hdk⟩, hne⟩
      have hdpos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdn (by omega)
      have hdle : d ≤ n := Nat.le_of_dvd (by omega) hdn
      exact ⟨⟨hdpos, le_trans hdle hn.2⟩, hdn, hdk⟩
    · rintro ⟨⟨hdpos, _⟩, hdn, hdk⟩
      refine ⟨⟨hdn, hdk⟩, ?_⟩
      exact (Nat.gcd_pos_of_pos_left k (by omega)).ne'
  calc
    ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 n, Nat.gcd n k
      = ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 n,
          ∑ d ∈ Finset.Icc 1 N, if d ∣ n ∧ d ∣ k then Nat.totient d else 0 := by
        refine Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun k hk => h1 n hn k hk
    _ = ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 N,
          ∑ k ∈ Finset.Icc 1 n, if d ∣ n ∧ d ∣ k then Nat.totient d else 0 := by
        refine Finset.sum_congr rfl fun n _ => Finset.sum_comm
    _ = ∑ d ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          ∑ k ∈ Finset.Icc 1 n, if d ∣ n ∧ d ∣ k then Nat.totient d else 0 := Finset.sum_comm
    _ = ∑ d ∈ Finset.Icc 1 N, Nat.totient d * T (N / d) := by
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [Finset.mem_Icc] at hd
        rw [← sum_Icc_id (N / d), Finset.mul_sum]
        have hinner : ∀ n ∈ Finset.Icc 1 N,
            (∑ k ∈ Finset.Icc 1 n, if d ∣ n ∧ d ∣ k then Nat.totient d else 0) =
              if d ∣ n then Nat.totient d * (n / d) else 0 := by
          intro n hn
          rw [Finset.mem_Icc] at hn
          by_cases hdn : d ∣ n
          · simp only [hdn, true_and, if_true]
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
            congr 1
            have hcard : ((Finset.Icc 1 n).filter (fun k => d ∣ k)).card =
                (Finset.Icc 1 (n / d)).card := by
              refine Finset.card_bij (fun k _ => k / d) ?_ ?_ ?_
              · intro k hk
                simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
                rcases hk.2 with ⟨j, rfl⟩
                have hj : j ≥ 1 := by
                  rcases j with _ | j
                  · simp at hk
                  · omega
                rw [Nat.mul_div_cancel_left j (by omega)]
                exact ⟨hj, (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa [mul_comm] using hk.1.2)⟩
              · intro k₁ hk₁ k₂ hk₂ heq
                simp only [Finset.mem_filter] at hk₁ hk₂
                rw [← Nat.mul_div_cancel' hk₁.2, ← Nat.mul_div_cancel' hk₂.2, heq]
              · intro j hj
                rw [Finset.mem_Icc] at hj
                refine ⟨d * j, ?_, Nat.mul_div_cancel_left j (by omega)⟩
                simp only [Finset.mem_filter, Finset.mem_Icc, dvd_mul_right, and_true]
                exact ⟨by nlinarith, (Nat.le_div_iff_mul_le (by omega)).mp hj.2 |> fun h => by linarith⟩
            simpa [Nat.card_Icc] using hcard
          · simp [hdn]
        rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
        refine Finset.sum_bij (fun n _ => n / d) ?_ ?_ ?_ ?_
        · intro n hn
          simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
          rcases hn.2 with ⟨m, rfl⟩
          have hm : m ≥ 1 := by
            rcases m with _ | m
            · simp at hn
            · omega
          rw [Nat.mul_div_cancel_left m (by omega)]
          exact ⟨hm, (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa [mul_comm] using hn.1.2)⟩
        · intro n₁ hn₁ n₂ hn₂ heq
          simp only [Finset.mem_filter] at hn₁ hn₂
          rw [← Nat.mul_div_cancel' hn₁.2, ← Nat.mul_div_cancel' hn₂.2, heq]
        · intro m hm
          rw [Finset.mem_Icc] at hm
          refine ⟨d * m, ?_, Nat.mul_div_cancel_left m (by omega)⟩
          simp only [Finset.mem_filter, Finset.mem_Icc, dvd_mul_right, and_true]
          exact ⟨by nlinarith, (Nat.le_div_iff_mul_le (by omega)).mp hm.2 |> fun h => by linarith⟩
        · intro n _
          rfl

lemma totient_eq_sum_moebius (d : ℕ) (hd : 0 < d) :
    (Nat.totient d : ℤ) =
      ∑ x ∈ d.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℤ) * (x.2 : ℤ) := by
  have h := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℤ)
    (f := fun n => (Nat.totient n : ℤ)) (g := fun n => (n : ℤ))).mp
  exact (h (fun n _ => by exact_mod_cast Nat.sum_totient n) d hd).symm

lemma S1_eq_sum_moebius (N : ℕ) :
    (S1 N : ℤ) = ∑ a ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius a : ℤ) * (F (N / a) : ℤ) := by
  rw [S1_eq_sum_totient]
  push_cast
  have h1 : ∑ d ∈ Finset.Icc 1 N, (Nat.totient d : ℤ) * (T (N / d) : ℤ) =
      ∑ d ∈ Finset.Icc 1 N,
        ∑ x ∈ d.divisorsAntidiagonal,
          (ArithmeticFunction.moebius x.1 : ℤ) * (x.2 : ℤ) * (T (N / d) : ℤ) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Finset.mem_Icc] at hd
    rw [totient_eq_sum_moebius d (by omega), Finset.sum_mul]
  rw [h1]
  simp only [F, Nat.cast_sum, Nat.cast_mul, Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => ⟨p.2.1, p.2.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨d, ⟨a, b⟩⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal] at hp ⊢
    rcases hp with ⟨⟨hd1, hdN⟩, ⟨hab, hd0⟩⟩
    have ha : 1 ≤ a := by
      rcases a with _ | a
      · simp at hab; omega
      · omega
    have hb : 1 ≤ b := by
      rcases b with _ | b
      · simp at hab; omega
      · omega
    refine ⟨⟨ha, ?_⟩, ⟨hb, ?_⟩⟩
    · calc a = a * 1 := (mul_one a).symm
        _ ≤ a * b := Nat.mul_le_mul_left a hb
        _ = d := hab
        _ ≤ N := hdN
    · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm, hab]; exact hdN)
  · rintro ⟨d₁, ⟨a₁, b₁⟩⟩ hp₁ ⟨d₂, ⟨a₂, b₂⟩⟩ hp₂ heq
    simp only [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal] at hp₁ hp₂
    cases heq
    have hd : d₁ = d₂ := by rw [← hp₁.2.1, ← hp₂.2.1]
    subst hd
    rfl
  · rintro ⟨a, b⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨ha1, haN⟩, ⟨hb1, hbdiv⟩⟩
    have habN : a * b ≤ N := by
      have := (Nat.le_div_iff_mul_le (by omega)).mp hbdiv
      linarith
    refine ⟨⟨a * b, (a, b)⟩, ?_, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal]
    exact ⟨⟨by nlinarith, habN⟩, trivial, by nlinarith⟩
  · rintro ⟨d, ⟨a, b⟩⟩ hp
    simp only [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal] at hp
    rw [← hp.2.1, Nat.div_div_eq_div_mul]
    ring

lemma F_hyperbola (M : ℕ) :
    F M + (T (Nat.sqrt M)) ^ 2 = 2 * ∑ b ∈ Finset.Icc 1 (Nat.sqrt M), b * T (M / b) := by
  set K := Nat.sqrt M
  set S := (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun p : ℕ × ℕ => p.1 * p.2 ≤ M)
  set A := S.filter (fun p => p.1 ≤ K)
  set B := S.filter (fun p => p.2 ≤ K)
  have hS_union : A ∪ B = S := by
    ext ⟨b, r⟩
    simp only [A, B, S, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      by_cases hb : b ≤ K
      · exact Or.inl ⟨h, hb⟩
      · right
        refine ⟨h, ?_⟩
        by_contra hr
        have hlt : M < (K + 1) * (K + 1) := Nat.lt_succ_sqrt M
        have : (K + 1) * (K + 1) ≤ b * r := Nat.mul_le_mul (by omega) (by omega)
        omega
  have hS_inter : A ∩ B = Finset.Icc 1 K ×ˢ Finset.Icc 1 K := by
    ext ⟨b, r⟩
    simp only [A, B, S, Finset.mem_inter, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    have hK2 : K * K ≤ M := Nat.sqrt_le M
    have hKM : K ≤ M := Nat.sqrt_le_self M
    constructor
    · intro h
      exact ⟨⟨h.1.1.1.1.1, h.1.2⟩, ⟨h.1.1.1.2.1, h.2.2⟩⟩
    · rintro ⟨⟨hb1, hbK⟩, ⟨hr1, hrK⟩⟩
      have hbr : b * r ≤ M := le_trans (Nat.mul_le_mul hbK hrK) hK2
      exact ⟨⟨⟨⟨⟨hb1, le_trans hbK hKM⟩, ⟨hr1, le_trans hrK hKM⟩⟩, hbr⟩, hbK⟩,
        ⟨⟨⟨⟨hb1, le_trans hbK hKM⟩, ⟨hr1, le_trans hrK hKM⟩⟩, hbr⟩, hrK⟩⟩
  have hsum_ui := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := fun p : ℕ × ℕ => p.1 * p.2)
  rw [hS_union, hS_inter] at hsum_ui
  have hS_eval : ∑ p ∈ S, p.1 * p.2 = F M := by
    symm
    unfold F
    rw [Finset.sum_congr rfl fun b _ => by rw [← sum_Icc_id (M / b), Finset.mul_sum]]
    rw [Finset.sum_sigma']
    refine (Finset.sum_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_ (fun _ _ => rfl)).symm
    · rintro ⟨b, r⟩ hp
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_sigma] at hp ⊢
      exact ⟨hp.1.1, hp.1.2.1, (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hp.2)⟩
    · rintro ⟨b₁, r₁⟩ _ ⟨b₂, r₂⟩ _ h
      cases h; rfl
    · rintro ⟨b, r⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
      have hbr : b * r ≤ M := by
        have := (Nat.le_div_iff_mul_le (by omega)).mp hp.2.2
        linarith
      refine ⟨(b, r), ?_, rfl⟩
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      refine ⟨⟨hp.1, hp.2.1, ?_⟩, hbr⟩
      calc r = 1 * r := (one_mul r).symm
        _ ≤ b * r := Nat.mul_le_mul_right r hp.1.1
        _ ≤ M := hbr
  have hA_eval : ∑ p ∈ A, p.1 * p.2 = ∑ b ∈ Finset.Icc 1 K, b * T (M / b) := by
    symm
    rw [Finset.sum_congr rfl fun b _ => by rw [← sum_Icc_id (M / b), Finset.mul_sum]]
    rw [Finset.sum_sigma']
    refine (Finset.sum_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_ (fun _ _ => rfl)).symm
    · rintro ⟨b, r⟩ hp
      simp only [A, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_sigma] at hp ⊢
      exact ⟨⟨hp.1.1.1.1, hp.2⟩, hp.1.1.2.1,
        (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hp.1.2)⟩
    · rintro ⟨b₁, r₁⟩ _ ⟨b₂, r₂⟩ _ h
      cases h; rfl
    · rintro ⟨b, r⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
      have hKM : K ≤ M := Nat.sqrt_le_self M
      have hbr : b * r ≤ M := by
        have := (Nat.le_div_iff_mul_le (by omega)).mp hp.2.2
        linarith
      refine ⟨(b, r), ?_, rfl⟩
      simp only [A, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      refine ⟨⟨⟨⟨hp.1.1, le_trans hp.1.2 hKM⟩, hp.2.1, ?_⟩, hbr⟩, hp.1.2⟩
      calc r = 1 * r := (one_mul r).symm
        _ ≤ b * r := Nat.mul_le_mul_right r hp.1.1
        _ ≤ M := hbr
  have hB_eval : ∑ p ∈ B, p.1 * p.2 = ∑ p ∈ A, p.1 * p.2 := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ (fun p _ => mul_comm p.1 p.2)
    · rintro ⟨b, r⟩ hp
      simp only [A, B, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
      exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, by rw [mul_comm]; exact hp.1.2⟩, hp.2⟩
    · rintro ⟨b₁, r₁⟩ _ ⟨b₂, r₂⟩ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1
    · rintro ⟨b, r⟩ hp
      refine ⟨(r, b), ?_, rfl⟩
      simp only [A, B, S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
      exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, by rw [mul_comm]; exact hp.1.2⟩, hp.2⟩
  have hinter_eval : ∑ p ∈ Finset.Icc 1 K ×ˢ Finset.Icc 1 K, p.1 * p.2 = (T K) ^ 2 := by
    rw [Finset.sum_product, ← Finset.sum_mul_sum, sum_Icc_id, sq]
  rw [hS_eval, hinter_eval, hB_eval, hA_eval, ← two_mul] at hsum_ui
  exact hsum_ui

lemma S2_eq_add (N : ℕ) : S2 N = S2_r0 N + S2_rpos N := by
  unfold S2
  have hsplit : ∀ n ∈ Finset.Icc 1 N,
      ∑ k ∈ Finset.Icc 1 n, Nat.gcd n (n / k) =
        (∑ k ∈ (Finset.Icc 1 n).filter (fun k => n % k = 0), Nat.gcd n (n / k)) +
        (∑ k ∈ (Finset.Icc 1 n).filter (fun k => ¬ n % k = 0), Nat.gcd n (n / k)) := by
    intro n _
    exact (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) (fun k => n % k = 0) _).symm
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  congr 1
  · -- r = 0 part equals S2_r0 N
    unfold S2_r0
    rw [Finset.sum_congr rfl fun k _ => (sum_Icc_id (N / k)).symm]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
    · rintro ⟨n, k⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter] at hp ⊢
      rcases hp with ⟨⟨hn1, hnN⟩, ⟨hk1, hkn⟩, hmod⟩
      have hkn_le : k ≤ N := le_trans hkn hnN
      have hq1 : 1 ≤ n / k := Nat.div_pos hkn (by omega)
      have hqN : n / k ≤ N / k := Nat.div_le_div_right hnN
      exact ⟨⟨hk1, hkn_le⟩, ⟨hq1, hqN⟩⟩
    · rintro ⟨n₁, k₁⟩ hp₁ ⟨n₂, k₂⟩ hp₂ heq
      simp only [Finset.mem_sigma, Finset.mem_filter] at hp₁ hp₂
      have hk : k₁ = k₂ := by
        have := congrArg Sigma.fst heq
        simpa using this
      subst hk
      have hq : n₁ / k₁ = n₂ / k₁ := by
        have := congrArg Sigma.snd heq
        simpa using this
      have hn1 : n₁ = k₁ * (n₁ / k₁) := by
        have := Nat.div_add_mod n₁ k₁
        omega
      have hn2 : n₂ = k₁ * (n₂ / k₁) := by
        have := Nat.div_add_mod n₂ k₁
        omega
      have hn : n₁ = n₂ := by rw [hn1, hn2, hq]
      subst hn
      rfl
    · rintro ⟨k, q⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
      rcases hp with ⟨⟨hk1, hkN⟩, ⟨hq1, hqN⟩⟩
      have hkqN : k * q ≤ N := by
        have := (Nat.le_div_iff_mul_le (by omega)).mp hqN
        linarith
      refine ⟨⟨k * q, k⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter]
        exact ⟨⟨by nlinarith, hkqN⟩, ⟨hk1, by nlinarith⟩, Nat.mul_mod_right k q⟩
      · simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]
        exact Nat.mul_div_cancel_left q (by omega)
    · rintro ⟨n, k⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at hp
      have hdvd : n / k ∣ n := ⟨k, by
        have := Nat.div_add_mod n k
        linarith [hp.2.2]⟩
      exact Nat.gcd_eq_right hdvd
  · -- r > 0 part equals S2_rpos N
    have hgcd_eq : ∀ n ∈ Finset.Icc 1 N, ∀ k ∈ (Finset.Icc 1 n).filter (fun k => ¬ n % k = 0),
        Nat.gcd n (n / k) = ∑ d ∈ (Nat.gcd (n % k) (n / k)).divisors, Nat.totient d := by
      intro n _ k _
      rw [Nat.sum_totient]
      have hdiv : n = n % k + (n / k) * k := by
        have := Nat.div_add_mod n k
        linarith
      conv_lhs => arg 1; rw [hdiv]
      rw [Nat.gcd_comm, Nat.gcd_add_mul_left_right, Nat.gcd_comm]
    rw [Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun k hk => hgcd_eq n hn k hk]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    -- Rewrite RHS as a 4-fold sigma sum over (d, b, a, k)
    have hrhs : S2_rpos N =
        ∑ x ∈ ((((Finset.Icc 1 N).sigma fun d => Finset.Icc 1 (N / d)).sigma
            fun db => Finset.Icc 1 ((N / db.1 - db.2) / (db.1 * db.2 + 1))).sigma
            fun dba => Finset.Icc (dba.1.1 * dba.2 + 1) ((N / dba.1.1 - dba.2) / dba.1.2)),
          Nat.totient x.1.1.1 := by
      symm
      unfold S2_rpos T_mdb
      simp only [Finset.sum_sigma, Finset.sum_const, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun a _ => ?_
      rw [Nat.card_Icc, mul_comm]
      congr 1
      omega
    rw [hrhs]
    -- Direct bijection between ⟨⟨n, k⟩, d⟩ and ⟨⟨⟨d, b⟩, a⟩, k⟩
    refine Finset.sum_bij
      (fun p _ => ⟨⟨⟨p.2, (p.1.1 / p.1.2) / p.2⟩, (p.1.1 % p.1.2) / p.2⟩, p.1.2⟩)
      ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨⟨n, k⟩, d⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Nat.mem_divisors,
        Nat.dvd_gcd_iff] at hp ⊢
      rcases hp with ⟨⟨⟨hn1, hnN⟩, ⟨hk1, hkn⟩, hmod⟩, ⟨hdr, hdq⟩, hgne⟩
      set q := n / k
      set r := n % k
      have hqpos : 1 ≤ q := Nat.div_pos hkn (by omega)
      have hrpos : 1 ≤ r := Nat.pos_of_ne_zero hmod
      have hrlt : r < k := Nat.mod_lt n (by omega)
      have hdivmod : k * q + r = n := Nat.div_add_mod n k
      have hdpos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdr hrpos
      have hdle : d ≤ N := le_trans (Nat.le_of_dvd hrpos hdr) (le_trans (le_of_lt hrlt) (le_trans hkn hnN))
      set b := q / d
      set a := r / d
      have hdb : d * b = q := Nat.mul_div_cancel' hdq
      have hda : d * a = r := Nat.mul_div_cancel' hdr
      have hbpos : 1 ≤ b := by
        rcases b with _ | b
        · simp at hdb; omega
        · omega
      have hapos : 1 ≤ a := by
        rcases a with _ | a
        · simp at hda; omega
        · omega
      have hdn_le : b * k + a ≤ N / d := by
        refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
        calc (b * k + a) * d = k * (d * b) + d * a := by ring
          _ = k * q + r := by rw [hdb, hda]
          _ = n := hdivmod
          _ ≤ N := hnN
      have hb_le : b ≤ N / d := by
        have : b * 1 ≤ b * k + a := by nlinarith
        omega
      have hk_lo : d * a + 1 ≤ k := by omega
      have hk_hi : k ≤ (N / d - a) / b := by
        refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
        have : k * b = b * k := mul_comm k b
        omega
      have ha_hi : a ≤ (N / d - b) / (d * b + 1) := by
        refine (Nat.le_div_iff_mul_le (by positivity)).mpr ?_
        have h1 : b * (d * a + 1) + a ≤ b * k + a := by nlinarith
        have h2 : a * (d * b + 1) + b = b * (d * a + 1) + a := by ring
        omega
      exact ⟨⟨⟨⟨hdpos, hdle⟩, ⟨hbpos, hb_le⟩⟩, ⟨hapos, ha_hi⟩⟩, ⟨hk_lo, hk_hi⟩⟩
    · rintro ⟨⟨n₁, k₁⟩, d₁⟩ hp₁ ⟨⟨n₂, k₂⟩, d₂⟩ hp₂ heq
      simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff] at hp₁ hp₂
      have hk : k₁ = k₂ := by
        have := congrArg Sigma.snd heq
        simpa using this
      have h1 := congrArg Sigma.fst heq
      have hd : d₁ = d₂ := by
        have := congrArg (fun x => x.1.1) h1
        simpa using this
      subst hk; subst hd
      have hb : (n₁ / k₁) / d₁ = (n₂ / k₁) / d₁ := by
        have := congrArg (fun x => x.1.2) h1
        simpa using this
      have ha : (n₁ % k₁) / d₁ = (n₂ % k₁) / d₁ := by
        have := congrArg Sigma.snd h1
        simpa using this
      have hq : n₁ / k₁ = n₂ / k₁ := by
        rw [← Nat.mul_div_cancel' hp₁.2.1.2, ← Nat.mul_div_cancel' hp₂.2.1.2, hb]
      have hr : n₁ % k₁ = n₂ % k₁ := by
        rw [← Nat.mul_div_cancel' hp₁.2.1.1, ← Nat.mul_div_cancel' hp₂.2.1.1, ha]
      have hn : n₁ = n₂ := by
        rw [← Nat.div_add_mod n₁ k₁, ← Nat.div_add_mod n₂ k₁, hq, hr]
      subst hn
      rfl
    · rintro ⟨⟨⟨d, b⟩, a⟩, k⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
      rcases hp with ⟨⟨⟨⟨hd1, hdN⟩, ⟨hb1, hbN⟩⟩, ⟨ha1, haN⟩⟩, ⟨hklo, hkhi⟩⟩
      set n := k * (d * b) + d * a
      have hrlt : d * a < k := by omega
      have hq_eq : n / k = d * b := by
        have := Nat.mul_add_div (by omega : 0 < k) (d * b) (d * a)
        rw [Nat.div_eq_of_lt hrlt, add_zero] at this
        exact this
      have hr_eq : n % k = d * a := by
        have := Nat.mul_add_mod k (d * b) (d * a)
        rw [Nat.mod_eq_of_lt hrlt] at this
        exact this
      have hbk_le : b * k ≤ N / d - a := by
        have := (Nat.le_div_iff_mul_le (by omega)).mp hkhi
        linarith
      have ha_le_Nd : a ≤ N / d := by
        have := (Nat.le_div_iff_mul_le (by positivity)).mp haN
        have h1 : a ≤ a * (d * b + 1) := Nat.le_mul_of_pos_right a (by positivity)
        omega
      have hn_le : n ≤ N := by
        have h1 : b * k + a ≤ N / d := by omega
        have h2 : (b * k + a) * d ≤ N := (Nat.le_div_iff_mul_le (by omega)).mp h1
        have h3 : n = (b * k + a) * d := by dsimp only [n]; ring
        omega
      have hda1 : 1 ≤ d * a := Nat.mul_pos (by omega) (by omega)
      have hdb1 : 1 ≤ d * b := Nat.mul_pos (by omega) (by omega)
      have hn_ge1 : 1 ≤ n := by dsimp only [n]; omega
      have hk_len : k ≤ n := by
        dsimp only [n]
        have : k ≤ k * (d * b) := Nat.le_mul_of_pos_right k hdb1
        omega
      refine ⟨⟨⟨n, k⟩, d⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Nat.mem_divisors,
          Nat.dvd_gcd_iff]
        refine ⟨⟨⟨hn_ge1, hn_le⟩, ⟨by omega, hk_len⟩, ?_⟩, ?_⟩
        · rw [hr_eq]; positivity
        · rw [hr_eq, hq_eq]
          exact ⟨⟨dvd_mul_right d a, dvd_mul_right d b⟩,
            (Nat.gcd_pos_of_pos_left (d * b) (by positivity)).ne'⟩
      · simp only [hq_eq, hr_eq, Nat.mul_div_cancel_left b (by omega : 0 < d),
          Nat.mul_div_cancel_left a (by omega : 0 < d)]

/-! ### Section 2: Summability and Möbius L-series values at s = 2 -/

lemma summable_inv_sq : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
  hasSum_zeta_two.summable

lemma summable_log_div_sq : Summable (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ) ^ 2) := by
  have h1 : LSeriesSummable (LSeries.logMul 1) (2 : ℂ) := by
    apply LSeriesSummable_logMul_of_lt_re
    rw [LSeries.abscissaOfAbsConv_one]
    exact EReal.coe_lt_coe_iff.mpr (by norm_num)
  have hnorm : Summable (fun n : ℕ => ‖LSeries.term (LSeries.logMul 1) (2 : ℂ) n‖) :=
    h1.norm
  refine hnorm.congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp only [LSeries.term_of_ne_zero hn, LSeries.logMul, Pi.one_apply, mul_one, norm_div]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg n), Complex.norm_real]
    have hpow : ‖((n : ℝ) : ℂ) ^ (2 : ℂ)‖ = (n : ℝ) ^ 2 := by
      have h2 : (2 : ℂ) = ((2 : ℕ) : ℂ) := by norm_num
      rw [h2, Complex.cpow_natCast, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg n)]
    rw [hpow, Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn))]

lemma summable_moebius_div_sq :
    Summable (fun n : ℕ => (ArithmeticFunction.moebius n : ℝ) / (n : ℝ) ^ 2) := by
  refine summable_inv_sq.of_norm_bounded fun n => ?_
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg (n : ℝ))]
  gcongr
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)

lemma summable_moebius_log_div_sq :
    Summable (fun n : ℕ => (ArithmeticFunction.moebius n : ℝ) * Real.log (n : ℝ) / (n : ℝ) ^ 2) := by
  refine summable_log_div_sq.of_norm_bounded fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (sq_nonneg (n : ℝ)),
      abs_of_nonneg (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn))]
    have hmu : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
    have hlog : 0 ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
    gcongr
    nlinarith

lemma LSeries_moebius_two :
    LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) (2 : ℂ) = 6 / (Real.pi : ℂ) ^ 2 := by
  have hs : 1 < (2 : ℂ).re := by norm_num
  have hmul : LSeries 1 (2 : ℂ) * LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) (2 : ℂ) = 1 :=
    LSeries_one_mul_Lseries_moebius hs
  rw [LSeries_one_eq_riemannZeta hs, riemannZeta_two] at hmul
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hpi2 : (Real.pi : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hpi
  field_simp [hpi2] at hmul ⊢
  linear_combination hmul

lemma tsum_moebius_div_sq :
    ∑' n : ℕ, (ArithmeticFunction.moebius n : ℝ) / (n : ℝ) ^ 2 = 6 / Real.pi ^ 2 := by
  have hsum : LSeriesSummable (fun n => (ArithmeticFunction.moebius n : ℂ)) (2 : ℂ) :=
    ArithmeticFunction.LSeriesSummable_moebius_iff.mpr (by norm_num)
  have hre : (LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) (2 : ℂ)).re =
      ∑' n : ℕ, (LSeries.term (fun n => (ArithmeticFunction.moebius n : ℂ)) (2 : ℂ) n).re :=
    Complex.re_tsum hsum
  rw [LSeries_moebius_two] at hre
  have hlhs : (6 / (Real.pi : ℂ) ^ 2).re = 6 / Real.pi ^ 2 := by
    have : (6 / (Real.pi : ℂ) ^ 2) = (((6 / Real.pi ^ 2 : ℝ) : ℂ)) := by push_cast; rfl
    rw [this, Complex.ofReal_re]
  rw [hlhs] at hre
  rw [hre]
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn]
    have h2 : (2 : ℂ) = ((2 : ℕ) : ℂ) := by norm_num
    rw [h2, Complex.cpow_natCast]
    have : ((ArithmeticFunction.moebius n : ℂ) / (n : ℂ) ^ (2 : ℕ)) =
        (((ArithmeticFunction.moebius n : ℝ) / (n : ℝ) ^ 2 : ℝ) : ℂ) := by
      push_cast; rfl
    rw [this, Complex.ofReal_re]

lemma tsum_moebius_log_div_sq :
    ∑' n : ℕ, (ArithmeticFunction.moebius n : ℝ) * Real.log (n : ℝ) / (n : ℝ) ^ 2 =
      36 * (deriv riemannZeta (2 : ℂ)).re / Real.pi ^ 4 := by
  have hs : 1 < (2 : ℂ).re := by norm_num
  have hd1 : HasDerivAt riemannZeta (deriv riemannZeta (2 : ℂ)) (2 : ℂ) :=
    (differentiableAt_riemannZeta (by norm_num)).hasDerivAt
  have habs : LSeries.abscissaOfAbsConv (fun n => (ArithmeticFunction.moebius n : ℂ)) < (2 : ℂ).re := by
    rw [ArithmeticFunction.abscissaOfAbsConv_moebius]
    exact EReal.coe_lt_coe_iff.mpr (by norm_num)
  have hd2 : HasDerivAt (LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)))
      (-LSeries (LSeries.logMul (fun n => (ArithmeticFunction.moebius n : ℂ))) (2 : ℂ)) (2 : ℂ) :=
    LSeries_hasDerivAt habs
  have hprod : HasDerivAt (fun s => riemannZeta s * LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) s)
      (deriv riemannZeta (2 : ℂ) * LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) (2 : ℂ) +
        riemannZeta (2 : ℂ) * (-LSeries (LSeries.logMul (fun n => (ArithmeticFunction.moebius n : ℂ))) (2 : ℂ)))
      (2 : ℂ) := hd1.mul hd2
  have hev : (fun s => riemannZeta s * LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) s)
      =ᶠ[𝓝 (2 : ℂ)] fun _ => (1 : ℂ) := by
    have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds hs] with s hs'
    rw [← LSeries_one_eq_riemannZeta hs', LSeries_one_mul_Lseries_moebius hs']
  have hconst : HasDerivAt (fun _ : ℂ => (1 : ℂ)) 0 (2 : ℂ) := hasDerivAt_const (2 : ℂ) 1
  have hzero : deriv riemannZeta (2 : ℂ) * LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) (2 : ℂ) +
      riemannZeta (2 : ℂ) * (-LSeries (LSeries.logMul (fun n => (ArithmeticFunction.moebius n : ℂ))) (2 : ℂ)) = 0 :=
    (hprod.congr_of_eventuallyEq hev.symm).unique hconst
  rw [riemannZeta_two, LSeries_moebius_two] at hzero
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hLval : LSeries (LSeries.logMul (fun n => (ArithmeticFunction.moebius n : ℂ))) (2 : ℂ) =
      36 * deriv riemannZeta (2 : ℂ) / (Real.pi : ℂ) ^ 4 := by
    have hpi4 : (Real.pi : ℂ) ^ 4 ≠ 0 := pow_ne_zero 4 hpi
    have hpi2 : (Real.pi : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hpi
    field_simp [hpi2, hpi4] at hzero ⊢
    linear_combination -hzero
  have hsum : LSeriesSummable (LSeries.logMul (fun n => (ArithmeticFunction.moebius n : ℂ))) (2 : ℂ) :=
    LSeriesSummable_logMul_of_lt_re habs
  have hre : (LSeries (LSeries.logMul (fun n => (ArithmeticFunction.moebius n : ℂ))) (2 : ℂ)).re =
      ∑' n : ℕ, (LSeries.term (LSeries.logMul (fun n => (ArithmeticFunction.moebius n : ℂ))) (2 : ℂ) n).re :=
    Complex.re_tsum hsum
  rw [hLval] at hre
  have hrhs : (36 * deriv riemannZeta (2 : ℂ) / (Real.pi : ℂ) ^ 4).re =
      36 * (deriv riemannZeta (2 : ℂ)).re / Real.pi ^ 4 := by
    have hdiv : 36 * deriv riemannZeta (2 : ℂ) / (Real.pi : ℂ) ^ 4 =
        (((36 / Real.pi ^ 4 : ℝ) : ℂ)) * deriv riemannZeta (2 : ℂ) := by
      push_cast; ring
    rw [hdiv, Complex.re_ofReal_mul]
    ring
  rw [hrhs] at hre
  rw [hre]
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn, LSeries.logMul]
    have h2 : (2 : ℂ) = ((2 : ℕ) : ℂ) := by norm_num
    rw [h2, Complex.cpow_natCast, ← Complex.ofReal_natCast,
      ← Complex.ofReal_log (Nat.cast_nonneg n)]
    have : ((Real.log (n : ℝ) : ℂ) * (ArithmeticFunction.moebius n : ℂ) / ((n : ℝ) : ℂ) ^ (2 : ℕ)) =
        (((ArithmeticFunction.moebius n : ℝ) * Real.log (n : ℝ) / (n : ℝ) ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [this, Complex.ofReal_re]

/-! ### Section 3: Asymptotics of F(M) -/

lemma tendsto_nat_sqrt_atTop : Tendsto Nat.sqrt atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  exact ⟨b * b, fun n hn => by rw [Nat.le_sqrt]; exact hn⟩

lemma tendsto_sqrt_div_self :
    Tendsto (fun M : ℕ => (Nat.sqrt M : ℝ) / (M : ℝ)) atTop (𝓝 0) := by
  have hle : ∀ᶠ M : ℕ in atTop, ‖(Nat.sqrt M : ℝ) / (M : ℝ)‖ ≤ 1 / (Nat.sqrt M : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with M hM
    have hKpos : (0 : ℝ) < (Nat.sqrt M : ℝ) := by
      exact_mod_cast Nat.sqrt_pos.mpr (by omega)
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hK2 : (Nat.sqrt M : ℝ) ^ 2 ≤ (M : ℝ) := by
      have := Nat.sqrt_le M
      exact_mod_cast (by simpa [sq] using this : (Nat.sqrt M) ^ 2 ≤ M)
    rw [Real.norm_of_nonneg (by positivity), div_le_div_iff₀ hMpos hKpos]
    nlinarith
  refine squeeze_zero_norm' hle ?_
  exact tendsto_one_div_atTop_nhds_zero_nat.comp tendsto_nat_sqrt_atTop

lemma tendsto_sqrt_sq_div_self :
    Tendsto (fun M : ℕ => ((Nat.sqrt M : ℝ) ^ 2) / (M : ℝ)) atTop (𝓝 1) := by
  have hlow : Tendsto (fun M : ℕ => (1 : ℝ) - 2 * ((Nat.sqrt M : ℝ) / (M : ℝ)) - 1 / (M : ℝ))
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun M : ℕ => (1 : ℝ) - 2 * ((Nat.sqrt M : ℝ) / (M : ℝ)) - 1 / (M : ℝ))
        atTop (𝓝 (1 - 2 * 0 - 0)) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_sqrt_div_self.const_mul 2)).sub
        tendsto_one_div_atTop_nhds_zero_nat
    simpa using h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with M hM
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hlt : (M : ℝ) < ((Nat.sqrt M : ℝ) + 1) ^ 2 := by
      have := Nat.lt_succ_sqrt M
      exact_mod_cast (by simpa [sq] using this : M < (Nat.sqrt M + 1) ^ 2)
    rw [le_div_iff₀ hMpos]
    field_simp [hMpos.ne']
    nlinarith
  · filter_upwards [Filter.eventually_ge_atTop 1] with M hM
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hle : (Nat.sqrt M : ℝ) ^ 2 ≤ (M : ℝ) := by
      have := Nat.sqrt_le M
      exact_mod_cast (by simpa [sq] using this : (Nat.sqrt M) ^ 2 ≤ M)
    exact (div_le_one hMpos).mpr hle

lemma term_hyperbola_err (M b : ℕ) (hb : 1 ≤ b) (hbM : b ≤ M) :
    |2 * (b : ℝ) * (T (M / b) : ℝ) - (M : ℝ) ^ 2 / (b : ℝ)| ≤ 2 * (M : ℝ) := by
  set q := M / b
  set r := M % b
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hdiv : (M : ℝ) = (b : ℝ) * (q : ℝ) + (r : ℝ) := by
    exact_mod_cast (Nat.div_add_mod M b).symm
  have hrlt : (r : ℝ) < (b : ℝ) := by exact_mod_cast Nat.mod_lt M (by omega)
  have hrnn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have hqnn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hbM' : (b : ℝ) ≤ (M : ℝ) := by exact_mod_cast hbM
  have h2T : 2 * (b : ℝ) * (T q : ℝ) = (b : ℝ) * (q : ℝ) * ((q : ℝ) + 1) := by
    rw [T_cast_real]; ring
  have halg : 2 * (b : ℝ) * (T q : ℝ) - (M : ℝ) ^ 2 / (b : ℝ) =
      (q : ℝ) * ((b : ℝ) - 2 * (r : ℝ)) - (r : ℝ) ^ 2 / (b : ℝ) := by
    rw [h2T, hdiv]
    field_simp [hbpos.ne']
    ring
  rw [halg, abs_le]
  have hr2 : (r : ℝ) ^ 2 / (b : ℝ) ≤ (b : ℝ) := by
    rw [div_le_iff₀ hbpos]; nlinarith
  have hr2_nn : 0 ≤ (r : ℝ) ^ 2 / (b : ℝ) := by positivity
  constructor <;> nlinarith

lemma tendsto_F_div_sq_sub_log :
    Tendsto (fun M : ℕ => (F M : ℝ) / (M : ℝ) ^ 2 - (1 / 2) * Real.log (M : ℝ))
      atTop (𝓝 (Real.eulerMascheroniConstant - 1 / 4)) := by
  have h1 : Tendsto (fun M : ℕ => ((harmonic (Nat.sqrt M) : ℝ) - Real.log (Nat.sqrt M : ℝ)))
      atTop (𝓝 Real.eulerMascheroniConstant) :=
    Real.tendsto_harmonic_sub_log.comp tendsto_nat_sqrt_atTop
  have h2 : Tendsto (fun M : ℕ => (1 / 2 : ℝ) * Real.log (((Nat.sqrt M : ℝ) ^ 2) / (M : ℝ)))
      atTop (𝓝 0) := by
    have hlog : Tendsto (fun M : ℕ => Real.log (((Nat.sqrt M : ℝ) ^ 2) / (M : ℝ)))
        atTop (𝓝 (Real.log 1)) :=
      (Real.continuousAt_log one_ne_zero).tendsto.comp tendsto_sqrt_sq_div_self
    simpa [Real.log_one] using hlog.const_mul (1 / 2 : ℝ)
  have h3 : Tendsto (fun M : ℕ => ((T (Nat.sqrt M) : ℝ) ^ 2) / (M : ℝ) ^ 2)
      atTop (𝓝 (1 / 4 : ℝ)) := by
    have hKinv : Tendsto (fun M : ℕ => (1 : ℝ) + 1 / (Nat.sqrt M : ℝ)) atTop (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_one_div_atTop_nhds_zero_nat.comp tendsto_nat_sqrt_atTop)
      simpa using h
    have hprod : Tendsto (fun M : ℕ =>
        (1 / 4 : ℝ) * (((Nat.sqrt M : ℝ) ^ 2) / (M : ℝ)) ^ 2 * (1 + 1 / (Nat.sqrt M : ℝ)) ^ 2)
        atTop (𝓝 ((1 / 4 : ℝ) * 1 ^ 2 * 1 ^ 2)) :=
      ((tendsto_sqrt_sq_div_self.pow 2).const_mul (1 / 4 : ℝ)).mul (hKinv.pow 2)
    rw [show (1 / 4 : ℝ) * 1 ^ 2 * 1 ^ 2 = 1 / 4 by norm_num] at hprod
    refine hprod.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with M hM
    have hKpos : (Nat.sqrt M : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.sqrt_pos.mpr (by omega : 0 < M)).ne'
    have hMpos : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
    rw [T_cast_real]
    field_simp [hKpos, hMpos]
    ring
  have h4 : Tendsto (fun M : ℕ =>
      (2 * ∑ b ∈ Finset.Icc 1 (Nat.sqrt M), (b : ℝ) * (T (M / b) : ℝ)) / (M : ℝ) ^ 2 -
        (harmonic (Nat.sqrt M) : ℝ))
      atTop (𝓝 0) := by
    have hbound : ∀ᶠ M : ℕ in atTop,
        ‖(2 * ∑ b ∈ Finset.Icc 1 (Nat.sqrt M), (b : ℝ) * (T (M / b) : ℝ)) / (M : ℝ) ^ 2 -
          (harmonic (Nat.sqrt M) : ℝ)‖ ≤ 2 * ((Nat.sqrt M : ℝ) / (M : ℝ)) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with M hM
      have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      have hharm : (harmonic (Nat.sqrt M) : ℝ) =
          ∑ b ∈ Finset.Icc 1 (Nat.sqrt M), (1 : ℝ) / (b : ℝ) := by
        simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
      have hdiff : (2 * ∑ b ∈ Finset.Icc 1 (Nat.sqrt M), (b : ℝ) * (T (M / b) : ℝ)) / (M : ℝ) ^ 2 -
            (harmonic (Nat.sqrt M) : ℝ) =
          (∑ b ∈ Finset.Icc 1 (Nat.sqrt M), (2 * (b : ℝ) * (T (M / b) : ℝ) - (M : ℝ) ^ 2 / (b : ℝ))) /
            (M : ℝ) ^ 2 := by
        rw [hharm, Finset.mul_sum, Finset.sum_sub_distrib, sub_div, Finset.sum_div, Finset.sum_div,
          Finset.sum_div]
        congr 1
        · refine Finset.sum_congr rfl fun b _ => by ring
        · refine Finset.sum_congr rfl fun b _ => ?_
          field_simp [hMpos.ne']
      rw [hdiff, Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg (M : ℝ))]
      have hsum_le : |∑ b ∈ Finset.Icc 1 (Nat.sqrt M),
            (2 * (b : ℝ) * (T (M / b) : ℝ) - (M : ℝ) ^ 2 / (b : ℝ))| ≤
          ∑ b ∈ Finset.Icc 1 (Nat.sqrt M), (2 * (M : ℝ)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b hb => ?_)
        rw [Finset.mem_Icc] at hb
        exact term_hyperbola_err M b hb.1 (le_trans hb.2 (Nat.sqrt_le_self M))
      have hcard : ∑ _b ∈ Finset.Icc 1 (Nat.sqrt M), (2 * (M : ℝ)) =
          (Nat.sqrt M : ℝ) * (2 * (M : ℝ)) := by
        simp [Nat.card_Icc]
      rw [hcard] at hsum_le
      calc _ ≤ (Nat.sqrt M : ℝ) * (2 * (M : ℝ)) / (M : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right hsum_le (sq_nonneg _)
        _ = 2 * ((Nat.sqrt M : ℝ) / (M : ℝ)) := by field_simp [hMpos.ne']
    refine squeeze_zero_norm' hbound ?_
    simpa using tendsto_sqrt_div_self.const_mul 2
  have hcomb : Tendsto (fun M : ℕ =>
      ((harmonic (Nat.sqrt M) : ℝ) - Real.log (Nat.sqrt M : ℝ)) +
      (1 / 2 : ℝ) * Real.log (((Nat.sqrt M : ℝ) ^ 2) / (M : ℝ)) +
      ((2 * ∑ b ∈ Finset.Icc 1 (Nat.sqrt M), (b : ℝ) * (T (M / b) : ℝ)) / (M : ℝ) ^ 2 -
        (harmonic (Nat.sqrt M) : ℝ)) -
      ((T (Nat.sqrt M) : ℝ) ^ 2) / (M : ℝ) ^ 2)
      atTop (𝓝 (Real.eulerMascheroniConstant + 0 + 0 - 1 / 4)) :=
    ((h1.add h2).add h4).sub h3
  rw [show Real.eulerMascheroniConstant + 0 + 0 - 1 / 4 =
      Real.eulerMascheroniConstant - 1 / 4 by ring] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with M hM
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hKpos : (0 : ℝ) < (Nat.sqrt M : ℝ) := by exact_mod_cast Nat.sqrt_pos.mpr (by omega : 0 < M)
  have hhyp : (F M : ℝ) =
      2 * (∑ b ∈ Finset.Icc 1 (Nat.sqrt M), (b : ℝ) * (T (M / b) : ℝ)) - (T (Nat.sqrt M) : ℝ) ^ 2 := by
    have hnat : (F M : ℝ) + (T (Nat.sqrt M) : ℝ) ^ 2 =
        2 * ∑ b ∈ Finset.Icc 1 (Nat.sqrt M), (b : ℝ) * (T (M / b) : ℝ) := by
      exact_mod_cast F_hyperbola M
    linarith
  have hlog : (1 / 2 : ℝ) * Real.log (((Nat.sqrt M : ℝ) ^ 2) / (M : ℝ)) =
      Real.log (Nat.sqrt M : ℝ) - (1 / 2 : ℝ) * Real.log (M : ℝ) := by
    rw [Real.log_div (pow_ne_zero 2 hKpos.ne') hMpos.ne', Real.log_pow]
    push_cast
    ring
  rw [hhyp, hlog, sub_div]
  ring

lemma F_div_sq_sub_log_bounded :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ M : ℕ, 1 ≤ M →
      |(F M : ℝ) / (M : ℝ) ^ 2 - (1 / 2) * Real.log (M : ℝ)| ≤ K₀ := by
  set f : ℕ → ℝ := fun M => (F M : ℝ) / (M : ℝ) ^ 2 - (1 / 2) * Real.log (M : ℝ)
  set L := Real.eulerMascheroniConstant - 1 / 4
  obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp tendsto_F_div_sq_sub_log) 1 zero_lt_one
  refine ⟨|L| + 1 + ∑ m ∈ Finset.range M₀, |f m|, by positivity, fun M _ => ?_⟩
  by_cases hM : M₀ ≤ M
  · have hdist : |f M - L| < 1 := by
      have := hM₀ M hM
      rwa [Real.dist_eq] at this
    have h1 : |f M| ≤ |L| + 1 := by
      have := abs_sub_abs_le_abs_sub (f M) L
      linarith
    have hsum : 0 ≤ ∑ m ∈ Finset.range M₀, |f m| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  · have hmem : M ∈ Finset.range M₀ := Finset.mem_range.mpr (by omega)
    have hle : |f M| ≤ ∑ m ∈ Finset.range M₀, |f m| :=
      Finset.single_le_sum (f := fun m => |f m|) (fun _ _ => abs_nonneg _) hmem
    linarith [abs_nonneg L]

/-! ### Section 4: Asymptotics of S1(N) via Tannery -/

lemma one_add_log_div_antitone {x y : ℝ} (hy : 1 ≤ y) (hyx : y ≤ x) :
    (1 + Real.log x) / x ≤ (1 + Real.log y) / y := by
  have hypos : 0 < y := by linarith
  have hxpos : 0 < x := by linarith
  have hlog : Real.log (x / y) ≤ x / y - 1 := Real.log_le_sub_one_of_pos (div_pos hxpos hypos)
  rw [Real.log_div hxpos.ne' hypos.ne'] at hlog
  have hlogy : 0 ≤ Real.log y := Real.log_nonneg hy
  have hxy : 0 ≤ x / y - 1 := by rw [sub_nonneg, one_le_div hypos]; exact hyx
  have hstep : Real.log x - Real.log y ≤ (x / y - 1) * (1 + Real.log y) := by nlinarith
  have hmul : y * (Real.log x - Real.log y) ≤ (x - y) * (1 + Real.log y) := by
    have := mul_le_mul_of_nonneg_left hstep hypos.le
    have heq : y * ((x / y - 1) * (1 + Real.log y)) = (x - y) * (1 + Real.log y) := by
      field_simp [hypos.ne']
    linarith
  rw [div_le_div_iff₀ hxpos hypos]
  linarith

lemma tendsto_div_nat_div_self (a : ℕ) (ha : 1 ≤ a) :
    Tendsto (fun N : ℕ => ((N / a : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 (1 / (a : ℝ))) := by
  have hapos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hlow : Tendsto (fun N : ℕ => (1 : ℝ) / (a : ℝ) - 1 / (N : ℝ)) atTop (𝓝 (1 / (a : ℝ))) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ) / (a : ℝ))).sub tendsto_one_div_atTop_nhds_zero_nat
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hmod : (N : ℝ) = (a : ℝ) * ((N / a : ℕ) : ℝ) + ((N % a : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod N a).symm
    have hlt : ((N % a : ℕ) : ℝ) < (a : ℝ) := by exact_mod_cast Nat.mod_lt N (by omega)
    rw [sub_le_iff_le_add, div_le_iff₀ hapos]
    have h1 : (1 : ℝ) ≤ (a : ℝ) * (((N / a : ℕ) : ℝ) / (N : ℝ) + 1 / (N : ℝ)) := by
      have : (a : ℝ) * (((N / a : ℕ) : ℝ) / (N : ℝ) + 1 / (N : ℝ)) =
          ((a : ℝ) * ((N / a : ℕ) : ℝ) + (a : ℝ)) / (N : ℝ) := by ring
      rw [this, one_le_div hNpos]
      linarith
    have h2 : (1 : ℝ) / (a : ℝ) ≤ ((N / a : ℕ) : ℝ) / (N : ℝ) + 1 / (N : ℝ) :=
      (div_le_iff₀ hapos).mpr (by linarith)
    linarith
  · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hle : (a : ℝ) * ((N / a : ℕ) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast Nat.mul_div_le N a
    rw [div_le_div_iff₀ hNpos hapos]
    linarith

lemma tendsto_log_div_self :
    Tendsto (fun N : ℕ => Real.log (N : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  simp only [pow_one, one_mul, add_zero] at h
  exact h.comp tendsto_natCast_atTop_atTop

lemma tendsto_S1 :
    Tendsto (fun N : ℕ => (S1 N : ℝ) / (N : ℝ) ^ 2 - (3 / Real.pi ^ 2) * Real.log (N : ℝ))
      atTop (𝓝 ((3 / Real.pi ^ 2) * (-1 / 2 + 2 * Real.eulerMascheroniConstant
        - 6 * (deriv riemannZeta (2 : ℂ)).re / Real.pi ^ 2))) := by
  set g : ℕ → ℕ → ℝ := fun N a =>
    if a = 0 then 0 else
      (ArithmeticFunction.moebius a : ℝ) *
        ((F (N / a) : ℝ) / (N : ℝ) ^ 2 - (1 / 2) * Real.log (N : ℝ) / (a : ℝ) ^ 2)
  set lim : ℕ → ℝ := fun a =>
    if a = 0 then 0 else
      (ArithmeticFunction.moebius a : ℝ) *
        ((Real.eulerMascheroniConstant - 1 / 4) / (a : ℝ) ^ 2 -
          (1 / 2) * Real.log (a : ℝ) / (a : ℝ) ^ 2)
  obtain ⟨K₀, hK₀nn, hK₀⟩ := F_div_sq_sub_log_bounded
  set bound : ℕ → ℝ := fun a =>
    (K₀ + 2) * ((1 : ℝ) / (a : ℝ) ^ 2 + Real.log (a : ℝ) / (a : ℝ) ^ 2)
  have hbound_sum : Summable bound :=
    (summable_inv_sq.add summable_log_div_sq).mul_left (K₀ + 2)
  have hpt : ∀ a : ℕ, Tendsto (fun N => g N a) atTop (𝓝 (lim a)) := by
    intro a
    rcases eq_or_ne a 0 with rfl | ha0
    · simp only [g, lim, if_true]
      exact tendsto_const_nhds
    · have ha1 : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr ha0
      have hapos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
      have hdiv_top : Tendsto (fun N : ℕ => N / a) atTop atTop := by
        rw [tendsto_atTop_atTop]
        intro b
        exact ⟨b * a, fun N hN => (Nat.le_div_iff_mul_le (by omega)).mpr hN⟩
      have hrat := tendsto_div_nat_div_self a ha1
      have hT1 : Tendsto (fun N : ℕ =>
          ((F (N / a) : ℝ) / ((N / a : ℕ) : ℝ) ^ 2 - (1 / 2) * Real.log ((N / a : ℕ) : ℝ)) *
            (((N / a : ℕ) : ℝ) / (N : ℝ)) ^ 2)
          atTop (𝓝 ((Real.eulerMascheroniConstant - 1 / 4) * (1 / (a : ℝ)) ^ 2)) :=
        (tendsto_F_div_sq_sub_log.comp hdiv_top).mul (hrat.pow 2)
      have hT2 : Tendsto (fun N : ℕ =>
          (1 / 2 : ℝ) * (((N / a : ℕ) : ℝ) / (N : ℝ)) ^ 2 *
            Real.log (((N / a : ℕ) : ℝ) / (N : ℝ)))
          atTop (𝓝 ((1 / 2 : ℝ) * (1 / (a : ℝ)) ^ 2 * Real.log (1 / (a : ℝ)))) :=
        ((hrat.pow 2).const_mul (1 / 2 : ℝ)).mul
          ((Real.continuousAt_log (one_div_ne_zero hapos.ne')).tendsto.comp hrat)
      have hT3 : Tendsto (fun N : ℕ =>
          (1 / 2 : ℝ) * ((((N / a : ℕ) : ℝ) / (N : ℝ)) ^ 2 - (1 / (a : ℝ)) ^ 2) *
            Real.log (N : ℝ))
          atTop (𝓝 0) := by
        have hmul0 : Tendsto (fun N : ℕ => (1 / (a : ℝ)) * (Real.log (N : ℝ) / (N : ℝ)))
            atTop (𝓝 0) := by
          simpa only [mul_zero] using tendsto_log_div_self.const_mul (1 / (a : ℝ))
        refine squeeze_zero_norm' ?_ hmul0
        filter_upwards [Filter.eventually_ge_atTop 1] with N hN
        have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
        have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
        have hmod : (N : ℝ) = (a : ℝ) * ((N / a : ℕ) : ℝ) + ((N % a : ℕ) : ℝ) := by
          exact_mod_cast (Nat.div_add_mod N a).symm
        have hlt : ((N % a : ℕ) : ℝ) < (a : ℝ) := by exact_mod_cast Nat.mod_lt N (by omega)
        have hle1 : ((N / a : ℕ) : ℝ) / (N : ℝ) ≤ 1 / (a : ℝ) := by
          rw [div_le_div_iff₀ hNpos hapos]
          have : (a : ℝ) * ((N / a : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.mul_div_le N a
          linarith
        have hdiff : 1 / (a : ℝ) - ((N / a : ℕ) : ℝ) / (N : ℝ) ≤ 1 / (N : ℝ) := by
          have : 1 / (a : ℝ) - ((N / a : ℕ) : ℝ) / (N : ℝ) =
              ((N % a : ℕ) : ℝ) / ((a : ℝ) * (N : ℝ)) := by
            field_simp [hapos.ne', hNpos.ne']
            linarith
          rw [this, div_le_div_iff₀ (mul_pos hapos hNpos) hNpos]
          nlinarith
        have hsum_le : ((N / a : ℕ) : ℝ) / (N : ℝ) + 1 / (a : ℝ) ≤ 2 / (a : ℝ) := by
          have : 1 / (a : ℝ) + 1 / (a : ℝ) = 2 / (a : ℝ) := by ring
          linarith
        have hnn : 0 ≤ ((N / a : ℕ) : ℝ) / (N : ℝ) := by positivity
        have hsq_abs : |(((N / a : ℕ) : ℝ) / (N : ℝ)) ^ 2 - (1 / (a : ℝ)) ^ 2| ≤
            2 / ((a : ℝ) * (N : ℝ)) := by
          have hfac : (((N / a : ℕ) : ℝ) / (N : ℝ)) ^ 2 - (1 / (a : ℝ)) ^ 2 =
              - ((1 / (a : ℝ) - ((N / a : ℕ) : ℝ) / (N : ℝ)) *
                (((N / a : ℕ) : ℝ) / (N : ℝ) + 1 / (a : ℝ))) := by ring
          rw [hfac, abs_neg, abs_of_nonneg (mul_nonneg (by linarith) (by positivity))]
          calc (1 / (a : ℝ) - ((N / a : ℕ) : ℝ) / (N : ℝ)) *
                (((N / a : ℕ) : ℝ) / (N : ℝ) + 1 / (a : ℝ))
              ≤ (1 / (N : ℝ)) * (2 / (a : ℝ)) :=
                mul_le_mul hdiff hsum_le (by positivity) (by positivity)
            _ = 2 / ((a : ℝ) * (N : ℝ)) := by ring
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
          abs_of_nonneg hlogN]
        calc (1 / 2 : ℝ) * |(((N / a : ℕ) : ℝ) / (N : ℝ)) ^ 2 - (1 / (a : ℝ)) ^ 2| * Real.log (N : ℝ)
            ≤ (1 / 2 : ℝ) * (2 / ((a : ℝ) * (N : ℝ))) * Real.log (N : ℝ) := by
              gcongr
          _ = 1 / (a : ℝ) * (Real.log (N : ℝ) / (N : ℝ)) := by ring
      have hinner : Tendsto (fun N : ℕ =>
          (F (N / a) : ℝ) / (N : ℝ) ^ 2 - (1 / 2) * Real.log (N : ℝ) / (a : ℝ) ^ 2)
          atTop (𝓝 ((Real.eulerMascheroniConstant - 1 / 4) / (a : ℝ) ^ 2 -
            (1 / 2) * Real.log (a : ℝ) / (a : ℝ) ^ 2)) := by
        have hcomb := (hT1.add hT2).add hT3
        have hlim_eq : (Real.eulerMascheroniConstant - 1 / 4) * (1 / (a : ℝ)) ^ 2 +
            (1 / 2 : ℝ) * (1 / (a : ℝ)) ^ 2 * Real.log (1 / (a : ℝ)) + 0 =
            (Real.eulerMascheroniConstant - 1 / 4) / (a : ℝ) ^ 2 -
              (1 / 2) * Real.log (a : ℝ) / (a : ℝ) ^ 2 := by
          rw [Real.log_div one_ne_zero hapos.ne', Real.log_one]
          ring
        rw [hlim_eq] at hcomb
        refine hcomb.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop a] with N hN
        have hMpos : (0 : ℝ) < ((N / a : ℕ) : ℝ) := by
          exact_mod_cast Nat.div_pos hN (by omega)
        have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
        rw [Real.log_div hMpos.ne' hNpos.ne']
        field_simp [hMpos.ne', hNpos.ne', hapos.ne']
        ring
      have hmul := hinner.const_mul (ArithmeticFunction.moebius a : ℝ)
      simpa only [g, lim, ha0, if_false] using hmul
  have hdom : ∀ᶠ N : ℕ in atTop, ∀ a : ℕ, ‖g N a‖ ≤ bound a := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN a
    rcases eq_or_ne a 0 with rfl | ha0
    · simp [g, bound]
    · have ha1 : 1 ≤ a := Nat.one_le_iff_ne_zero.mpr ha0
      have hapos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hloga : 0 ≤ Real.log (a : ℝ) := Real.log_nonneg (by exact_mod_cast ha1)
      have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
      have hmu : |(ArithmeticFunction.moebius a : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := a)
      simp only [g, ha0, if_false, Real.norm_eq_abs, abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) hmu).trans ?_
      by_cases haN : a ≤ N
      · set M := N / a
        have hM1 : 1 ≤ M := Nat.div_pos haN (by omega)
        have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
        have hMle : (M : ℝ) ≤ (N : ℝ) / (a : ℝ) := by
          rw [le_div_iff₀ hapos]
          exact_mod_cast (by simpa [mul_comm] using Nat.mul_div_le N a : M * a ≤ N)
        have hMge : (N : ℝ) / (2 * (a : ℝ)) ≤ (M : ℝ) := by
          have hlt : (N : ℝ) < (a : ℝ) * ((M : ℝ) + 1) := by
            have h1 : N < a * (N / a + 1) := by
              have := Nat.div_add_mod N a
              have := Nat.mod_lt N (by omega : 0 < a)
              linarith
            exact_mod_cast h1
          have hMge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
          rw [div_le_iff₀ (by positivity)]
          nlinarith
        have hdecomp : (F M : ℝ) / (N : ℝ) ^ 2 - (1 / 2) * Real.log (N : ℝ) / (a : ℝ) ^ 2 =
            ((F M : ℝ) / (M : ℝ) ^ 2 - (1 / 2) * Real.log (M : ℝ)) * ((M : ℝ) / (N : ℝ)) ^ 2 +
            (1 / 2) * ((M : ℝ) / (N : ℝ)) ^ 2 * Real.log ((M : ℝ) / (N : ℝ)) +
            (1 / 2) * (((M : ℝ) / (N : ℝ)) ^ 2 - (1 / (a : ℝ)) ^ 2) * Real.log (N : ℝ) := by
          rw [Real.log_div hMpos.ne' hNpos.ne']
          field_simp [hMpos.ne', hNpos.ne', hapos.ne']
          ring
        rw [hdecomp]
        have hrat_le : (M : ℝ) / (N : ℝ) ≤ 1 / (a : ℝ) := by
          rw [div_le_div_iff₀ hNpos hapos]
          have := (le_div_iff₀ hapos).mp hMle
          linarith
        have hrat_ge : 1 / (2 * (a : ℝ)) ≤ (M : ℝ) / (N : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hNpos]
          have := (div_le_iff₀ (by positivity)).mp hMge
          linarith
        have hrat_sq : ((M : ℝ) / (N : ℝ)) ^ 2 ≤ 1 / (a : ℝ) ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hrat_le 2
          simpa [one_div] using this
        have hB1 : |((F M : ℝ) / (M : ℝ) ^ 2 - (1 / 2) * Real.log (M : ℝ)) *
              ((M : ℝ) / (N : ℝ)) ^ 2| ≤ K₀ * (1 / (a : ℝ) ^ 2) := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg ((M : ℝ) / (N : ℝ)))]
          exact mul_le_mul (hK₀ M hM1) hrat_sq (sq_nonneg _) hK₀nn
        have hB2 : |(1 / 2 : ℝ) * ((M : ℝ) / (N : ℝ)) ^ 2 *
              Real.log ((M : ℝ) / (N : ℝ))| ≤
            (1 / 2 : ℝ) * (1 / (a : ℝ) ^ 2 + Real.log (a : ℝ) / (a : ℝ) ^ 2) := by
          have hlog_le : Real.log ((M : ℝ) / (N : ℝ)) ≤ 0 :=
            Real.log_nonpos (by positivity) (hrat_le.trans (by rw [div_le_one hapos]; exact_mod_cast ha1))
          have hlog_ge : -(Real.log (2 * (a : ℝ))) ≤ Real.log ((M : ℝ) / (N : ℝ)) := by
            have h := Real.log_le_log (by positivity) hrat_ge
            rwa [one_div, Real.log_inv] at h
          have hlog2 : Real.log 2 ≤ 1 := by
            have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
            linarith
          have hlog_abs : |Real.log ((M : ℝ) / (N : ℝ))| ≤ 1 + Real.log (a : ℝ) := by
            rw [abs_of_nonpos hlog_le]
            have h2a : Real.log (2 * (a : ℝ)) = Real.log 2 + Real.log (a : ℝ) :=
              Real.log_mul (by norm_num) hapos.ne'
            linarith
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
            abs_of_nonneg (sq_nonneg _)]
          calc (1 / 2 : ℝ) * ((M : ℝ) / (N : ℝ)) ^ 2 * |Real.log ((M : ℝ) / (N : ℝ))|
              ≤ (1 / 2 : ℝ) * (1 / (a : ℝ) ^ 2) * (1 + Real.log (a : ℝ)) := by
                gcongr
            _ = (1 / 2 : ℝ) * (1 / (a : ℝ) ^ 2 + Real.log (a : ℝ) / (a : ℝ) ^ 2) := by ring
        have hB3 : |(1 / 2 : ℝ) * (((M : ℝ) / (N : ℝ)) ^ 2 - (1 / (a : ℝ)) ^ 2) *
              Real.log (N : ℝ)| ≤
            1 / (a : ℝ) ^ 2 + Real.log (a : ℝ) / (a : ℝ) ^ 2 := by
          have hmod : (N : ℝ) = (a : ℝ) * (M : ℝ) + ((N % a : ℕ) : ℝ) := by
            exact_mod_cast (Nat.div_add_mod N a).symm
          have hlt : ((N % a : ℕ) : ℝ) < (a : ℝ) := by exact_mod_cast Nat.mod_lt N (by omega)
          have hdiff : 1 / (a : ℝ) - (M : ℝ) / (N : ℝ) ≤ 1 / (N : ℝ) := by
            have : 1 / (a : ℝ) - (M : ℝ) / (N : ℝ) = ((N % a : ℕ) : ℝ) / ((a : ℝ) * (N : ℝ)) := by
              field_simp [hapos.ne', hNpos.ne']
              linarith
            rw [this, div_le_div_iff₀ (mul_pos hapos hNpos) hNpos]
            nlinarith
          have hsq_abs : |((M : ℝ) / (N : ℝ)) ^ 2 - (1 / (a : ℝ)) ^ 2| ≤ 2 / ((a : ℝ) * (N : ℝ)) := by
            have hfac : ((M : ℝ) / (N : ℝ)) ^ 2 - (1 / (a : ℝ)) ^ 2 =
                -((1 / (a : ℝ) - (M : ℝ) / (N : ℝ)) * ((M : ℝ) / (N : ℝ) + 1 / (a : ℝ))) := by ring
            rw [hfac, abs_neg, abs_of_nonneg (mul_nonneg (by linarith) (by positivity))]
            have hsum_le : (M : ℝ) / (N : ℝ) + 1 / (a : ℝ) ≤ 2 / (a : ℝ) := by
              have : 1 / (a : ℝ) + 1 / (a : ℝ) = 2 / (a : ℝ) := by ring
              linarith
            calc (1 / (a : ℝ) - (M : ℝ) / (N : ℝ)) * ((M : ℝ) / (N : ℝ) + 1 / (a : ℝ))
                ≤ (1 / (N : ℝ)) * (2 / (a : ℝ)) :=
                  mul_le_mul hdiff hsum_le (by positivity) (by positivity)
              _ = 2 / ((a : ℝ) * (N : ℝ)) := by ring
          have hanti : Real.log (N : ℝ) / (N : ℝ) ≤ (1 + Real.log (a : ℝ)) / (a : ℝ) := by
            have h1 : Real.log (N : ℝ) / (N : ℝ) ≤ (1 + Real.log (N : ℝ)) / (N : ℝ) := by
              gcongr; linarith
            exact h1.trans (one_add_log_div_antitone (by exact_mod_cast ha1) (by exact_mod_cast haN))
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
            abs_of_nonneg hlogN]
          calc (1 / 2 : ℝ) * |((M : ℝ) / (N : ℝ)) ^ 2 - (1 / (a : ℝ)) ^ 2| * Real.log (N : ℝ)
              ≤ (1 / 2 : ℝ) * (2 / ((a : ℝ) * (N : ℝ))) * Real.log (N : ℝ) := by gcongr
            _ = (1 / (a : ℝ)) * (Real.log (N : ℝ) / (N : ℝ)) := by ring
            _ ≤ (1 / (a : ℝ)) * ((1 + Real.log (a : ℝ)) / (a : ℝ)) := by gcongr
            _ = 1 / (a : ℝ) ^ 2 + Real.log (a : ℝ) / (a : ℝ) ^ 2 := by ring
        calc |((F M : ℝ) / (M : ℝ) ^ 2 - (1 / 2) * Real.log (M : ℝ)) * ((M : ℝ) / (N : ℝ)) ^ 2 +
              (1 / 2) * ((M : ℝ) / (N : ℝ)) ^ 2 * Real.log ((M : ℝ) / (N : ℝ)) +
              (1 / 2) * (((M : ℝ) / (N : ℝ)) ^ 2 - (1 / (a : ℝ)) ^ 2) * Real.log (N : ℝ)|
            ≤ |((F M : ℝ) / (M : ℝ) ^ 2 - (1 / 2) * Real.log (M : ℝ)) * ((M : ℝ) / (N : ℝ)) ^ 2| +
              |(1 / 2) * ((M : ℝ) / (N : ℝ)) ^ 2 * Real.log ((M : ℝ) / (N : ℝ))| +
              |(1 / 2) * (((M : ℝ) / (N : ℝ)) ^ 2 - (1 / (a : ℝ)) ^ 2) * Real.log (N : ℝ)| := by
                have ht1 := abs_add_le
                  (((F M : ℝ) / (M : ℝ) ^ 2 - (1 / 2) * Real.log (M : ℝ)) * ((M : ℝ) / (N : ℝ)) ^ 2 +
                    (1 / 2) * ((M : ℝ) / (N : ℝ)) ^ 2 * Real.log ((M : ℝ) / (N : ℝ)))
                  ((1 / 2) * (((M : ℝ) / (N : ℝ)) ^ 2 - (1 / (a : ℝ)) ^ 2) * Real.log (N : ℝ))
                have ht2 := abs_add_le
                  (((F M : ℝ) / (M : ℝ) ^ 2 - (1 / 2) * Real.log (M : ℝ)) * ((M : ℝ) / (N : ℝ)) ^ 2)
                  ((1 / 2) * ((M : ℝ) / (N : ℝ)) ^ 2 * Real.log ((M : ℝ) / (N : ℝ)))
                linarith
          _ ≤ K₀ * (1 / (a : ℝ) ^ 2) +
              (1 / 2) * (1 / (a : ℝ) ^ 2 + Real.log (a : ℝ) / (a : ℝ) ^ 2) +
              (1 / (a : ℝ) ^ 2 + Real.log (a : ℝ) / (a : ℝ) ^ 2) := by
                linarith
          _ ≤ bound a := by
            simp only [bound]
            have h1 : 0 ≤ 1 / (a : ℝ) ^ 2 := by positivity
            have h2 : 0 ≤ Real.log (a : ℝ) / (a : ℝ) ^ 2 := by positivity
            nlinarith
      · have hdiv0 : N / a = 0 := Nat.div_eq_of_lt (by omega)
        have hF0 : F 0 = 0 := by simp [F]
        rw [hdiv0, hF0]
        simp only [Nat.cast_zero, zero_div, zero_sub, abs_neg]
        rw [abs_of_nonneg (by positivity)]
        have hlogle : Real.log (N : ℝ) ≤ Real.log (a : ℝ) :=
          Real.log_le_log hNpos (by exact_mod_cast (by omega : N ≤ a))
        simp only [bound]
        have h1 : 0 ≤ 1 / (a : ℝ) ^ 2 := by positivity
        have h2 : 0 ≤ Real.log (a : ℝ) / (a : ℝ) ^ 2 := by positivity
        have h3 : (1 / 2 : ℝ) * Real.log (N : ℝ) / (a : ℝ) ^ 2 ≤
            Real.log (a : ℝ) / (a : ℝ) ^ 2 := by
          have : (1 / 2 : ℝ) * Real.log (N : ℝ) ≤ Real.log (a : ℝ) := by linarith
          exact div_le_div_of_nonneg_right this (sq_nonneg _)
        nlinarith
  have htannery := tendsto_tsum_of_dominated_convergence hbound_sum hpt hdom
  have htsum_lim : ∑' a : ℕ, lim a =
      (3 / Real.pi ^ 2) * (-1 / 2 + 2 * Real.eulerMascheroniConstant
        - 6 * (deriv riemannZeta (2 : ℂ)).re / Real.pi ^ 2) := by
    have hsplit : ∀ a : ℕ, lim a =
        (Real.eulerMascheroniConstant - 1 / 4) * ((ArithmeticFunction.moebius a : ℝ) / (a : ℝ) ^ 2) -
        (1 / 2) * ((ArithmeticFunction.moebius a : ℝ) * Real.log (a : ℝ) / (a : ℝ) ^ 2) := by
      intro a
      rcases eq_or_ne a 0 with rfl | ha0
      · simp [lim]
      · simp only [lim, ha0, if_false]; ring
    simp_rw [hsplit]
    rw [Summable.tsum_sub (summable_moebius_div_sq.mul_left _) (summable_moebius_log_div_sq.mul_left _),
      tsum_mul_left, tsum_mul_left, tsum_moebius_div_sq, tsum_moebius_log_div_sq]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
    ring
  rw [htsum_lim] at htannery
  refine htannery.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hg_split : ∀ a : ℕ, g N a =
      (if a = 0 then 0 else (ArithmeticFunction.moebius a : ℝ) * (F (N / a) : ℝ) / (N : ℝ) ^ 2) -
      ((1 / 2) * Real.log (N : ℝ)) * ((ArithmeticFunction.moebius a : ℝ) / (a : ℝ) ^ 2) := by
    intro a
    rcases eq_or_ne a 0 with rfl | ha0
    · simp [g]
    · simp only [g, ha0, if_false]; ring
  simp_rw [hg_split]
  have hfin_supp : ∀ a ∉ Finset.Icc 1 N,
      (if a = 0 then 0 else (ArithmeticFunction.moebius a : ℝ) * (F (N / a) : ℝ) / (N : ℝ) ^ 2) = 0 := by
    intro a ha
    rcases eq_or_ne a 0 with rfl | ha0
    · simp
    · simp only [Finset.mem_Icc, not_and_or, not_le] at ha
      have hgt : N < a := by omega
      have hdiv0 : N / a = 0 := Nat.div_eq_of_lt hgt
      simp [ha0, hdiv0, F]
  have hsum1 : Summable (fun a : ℕ =>
      if a = 0 then 0 else (ArithmeticFunction.moebius a : ℝ) * (F (N / a) : ℝ) / (N : ℝ) ^ 2) :=
    summable_of_ne_finset_zero hfin_supp
  rw [Summable.tsum_sub hsum1 (summable_moebius_div_sq.mul_left _),
    tsum_eq_sum hfin_supp, tsum_mul_left, tsum_moebius_div_sq]
  have hS1_eq : ∑ a ∈ Finset.Icc 1 N,
      (if a = 0 then 0 else (ArithmeticFunction.moebius a : ℝ) * (F (N / a) : ℝ) / (N : ℝ) ^ 2) =
      (S1 N : ℝ) / (N : ℝ) ^ 2 := by
    have h1 : ∀ a ∈ Finset.Icc 1 N,
        (if a = 0 then 0 else (ArithmeticFunction.moebius a : ℝ) * (F (N / a) : ℝ) / (N : ℝ) ^ 2) =
        (ArithmeticFunction.moebius a : ℝ) * (F (N / a) : ℝ) / (N : ℝ) ^ 2 := by
      intro a ha
      rw [Finset.mem_Icc] at ha
      simp [show a ≠ 0 by omega]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_div]
    congr 1
    have hcast : ((S1 N : ℤ) : ℝ) =
        ∑ a ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius a : ℝ) * (F (N / a) : ℝ) := by
      exact_mod_cast S1_eq_sum_moebius N
    simpa using hcast.symm
  rw [hS1_eq]
  ring

/-! ### Section 5: Asymptotics of S2_r0(N) via Tannery -/

lemma tendsto_S2_r0 :
    Tendsto (fun N : ℕ => (S2_r0 N : ℝ) / (N : ℝ) ^ 2) atTop (𝓝 (Real.pi ^ 2 / 12)) := by
  set f0 : ℕ → ℕ → ℝ := fun N k =>
    if k = 0 then 0 else (T (N / k) : ℝ) / (N : ℝ) ^ 2
  set lim0 : ℕ → ℝ := fun k => (1 / 2 : ℝ) * ((1 : ℝ) / (k : ℝ) ^ 2)
  have hpt : ∀ k : ℕ, Tendsto (fun N => f0 N k) atTop (𝓝 (lim0 k)) := by
    intro k
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [f0, lim0, if_true, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, div_zero, mul_zero]
      exact tendsto_const_nhds
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      have hrat := tendsto_div_nat_div_self k hk1
      have hrat1 : Tendsto (fun N : ℕ => (((N / k : ℕ) : ℝ) + 1) / (N : ℝ))
          atTop (𝓝 (1 / (k : ℝ))) := by
        have h := hrat.add tendsto_one_div_atTop_nhds_zero_nat
        rw [add_zero] at h
        refine h.congr fun N => by ring
      have hprod := (hrat.mul hrat1).const_mul (1 / 2 : ℝ)
      have hlim_eq : (1 / 2 : ℝ) * ((1 / (k : ℝ)) * (1 / (k : ℝ))) = lim0 k := by
        simp only [lim0]; ring
      rw [hlim_eq] at hprod
      refine hprod.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      simp only [f0, hk0, if_false, T_cast_real]
      ring
  have hdom : ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, ‖f0 N k‖ ≤ (1 : ℝ) / (k : ℝ) ^ 2 := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN k
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [f0]
    · simp only [f0, hk0, if_false]
      rw [Real.norm_of_nonneg (by positivity)]
      by_cases hkN : k ≤ N
      · have hq1 : 1 ≤ N / k := Nat.div_pos hkN (by omega)
        have hq1' : (1 : ℝ) ≤ ((N / k : ℕ) : ℝ) := by exact_mod_cast hq1
        have hTle : (T (N / k) : ℝ) ≤ ((N / k : ℕ) : ℝ) ^ 2 := by
          rw [T_cast_real]; nlinarith
        have hkle : ((N / k : ℕ) : ℝ) ≤ (N : ℝ) / (k : ℝ) := by
          have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
          rw [le_div_iff₀ hkpos]
          exact_mod_cast (by simpa [mul_comm] using Nat.mul_div_le N k : (N / k) * k ≤ N)
        have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
        calc (T (N / k) : ℝ) / (N : ℝ) ^ 2
            ≤ ((N / k : ℕ) : ℝ) ^ 2 / (N : ℝ) ^ 2 := div_le_div_of_nonneg_right hTle (sq_nonneg _)
          _ ≤ ((N : ℝ) / (k : ℝ)) ^ 2 / (N : ℝ) ^ 2 :=
              div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hkle 2) (sq_nonneg _)
          _ = 1 / (k : ℝ) ^ 2 := by field_simp [hNpos.ne']
      · have hdiv0 : N / k = 0 := Nat.div_eq_of_lt (by omega)
        simp [hdiv0, T]
  have htannery := tendsto_tsum_of_dominated_convergence summable_inv_sq hpt hdom
  have htsum_lim : ∑' k : ℕ, lim0 k = Real.pi ^ 2 / 12 := by
    simp only [lim0]
    rw [tsum_mul_left, hasSum_zeta_two.tsum_eq]
    ring
  rw [htsum_lim] at htannery
  refine htannery.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N _
  have hsupp : ∀ k ∉ Finset.Icc 1 N, f0 N k = 0 := by
    intro k hk
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [f0]
    · simp only [Finset.mem_Icc, not_and_or, not_le] at hk
      have hdiv0 : N / k = 0 := Nat.div_eq_of_lt (by omega)
      simp [f0, hk0, hdiv0, T]
  rw [tsum_eq_sum hsupp]
  unfold S2_r0
  rw [Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_Icc] at hk
  simp [f0, show k ≠ 0 by omega]

/-! ### Section 6: Asymptotics of S2_rpos(N) via Tannery on ℕ × ℕ -/

lemma T_mdb_upper (M d b : ℕ) (hd : 1 ≤ d) (hb : 1 ≤ b) :
    (T_mdb M d b : ℝ) ≤ (M : ℝ) ^ 2 / (2 * (b : ℝ) * ((d : ℝ) * (b : ℝ) + 1)) := by
  set c : ℕ := d * b + 1
  set A : ℕ := (M - b) / c
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by positivity : 0 < c)
  have hterm : ∀ a ∈ Finset.Icc 1 A,
      (((M - a) / b - d * a : ℕ) : ℝ) ≤ ((M : ℝ) - (c : ℝ) * (a : ℝ)) / (b : ℝ) := by
    intro a ha
    rw [Finset.mem_Icc] at ha
    have ha_mul : a * c ≤ M - b := (Nat.le_div_iff_mul_le (by positivity)).mp ha.2
    have hMb : b ≤ M := by
      by_contra hlt
      have h0 : M - b = 0 := Nat.sub_eq_zero_of_le (by omega)
      have : a * c = 0 := by omega
      have : 0 < a * c := Nat.mul_pos (by omega) (by positivity)
      omega
    have hmain : (d * b + 1) * a + b ≤ M := by
      have : a * c = (d * b + 1) * a := by simp [c, mul_comm]
      omega
    have haM : a ≤ M := by
      have h1 : a ≤ (d * b + 1) * a := Nat.le_mul_of_pos_left a (by positivity)
      omega
    have hda_le : d * a ≤ (M - a) / b := by
      refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
      have : d * a * b + a ≤ M := by nlinarith
      omega
    rw [Nat.cast_sub hda_le, Nat.cast_mul]
    have hdiv_le : (((M - a) / b : ℕ) : ℝ) ≤ ((M : ℝ) - (a : ℝ)) / (b : ℝ) := by
      rw [le_div_iff₀ hbpos]
      have h1 : (M - a) / b * b ≤ M - a := Nat.div_mul_le_self (M - a) b
      have h2 : (((M - a) / b : ℕ) : ℝ) * (b : ℝ) ≤ ((M - a : ℕ) : ℝ) := by exact_mod_cast h1
      rwa [Nat.cast_sub haM] at h2
    have hc_eq : (c : ℝ) = (d : ℝ) * (b : ℝ) + 1 := by simp [c]
    rw [hc_eq]
    have : ((M : ℝ) - (a : ℝ)) / (b : ℝ) - (d : ℝ) * (a : ℝ) =
        ((M : ℝ) - ((d : ℝ) * (b : ℝ) + 1) * (a : ℝ)) / (b : ℝ) := by
      field_simp [hbpos.ne']; ring
    linarith
  have hsum_le : (T_mdb M d b : ℝ) ≤
      ((M : ℝ) * (A : ℝ) - (c : ℝ) * ((A : ℝ) * ((A : ℝ) + 1) / 2)) / (b : ℝ) := by
    unfold T_mdb
    rw [Nat.cast_sum]
    calc ∑ a ∈ Finset.Icc 1 A, (((M - a) / b - d * a : ℕ) : ℝ)
        ≤ ∑ a ∈ Finset.Icc 1 A, ((M : ℝ) - (c : ℝ) * (a : ℝ)) / (b : ℝ) :=
          Finset.sum_le_sum hterm
      _ = (∑ a ∈ Finset.Icc 1 A, ((M : ℝ) - (c : ℝ) * (a : ℝ))) / (b : ℝ) := by
          rw [Finset.sum_div]
      _ = ((M : ℝ) * (A : ℝ) - (c : ℝ) * ((A : ℝ) * ((A : ℝ) + 1) / 2)) / (b : ℝ) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
            ← Finset.mul_sum]
          have hsum_id : ∑ a ∈ Finset.Icc 1 A, (a : ℝ) = (A : ℝ) * ((A : ℝ) + 1) / 2 := by
            rw [← T_cast_real, ← sum_Icc_id A, Nat.cast_sum]
          rw [hsum_id]
          simp only [Nat.add_sub_cancel]
          ring
  have hquad : (M : ℝ) * (A : ℝ) - (c : ℝ) * ((A : ℝ) * ((A : ℝ) + 1) / 2) ≤
      (M : ℝ) ^ 2 / (2 * (c : ℝ)) := by
    have hdiff : (M : ℝ) ^ 2 / (2 * (c : ℝ)) -
        ((M : ℝ) * (A : ℝ) - (c : ℝ) * ((A : ℝ) * ((A : ℝ) + 1) / 2)) =
        ((M : ℝ) - (c : ℝ) * (A : ℝ)) ^ 2 / (2 * (c : ℝ)) + (c : ℝ) * (A : ℝ) / 2 := by
      field_simp [hcpos.ne']
      ring
    have hnn : 0 ≤ ((M : ℝ) - (c : ℝ) * (A : ℝ)) ^ 2 / (2 * (c : ℝ)) + (c : ℝ) * (A : ℝ) / 2 := by
      positivity
    linarith
  have hc_eq : (c : ℝ) = (d : ℝ) * (b : ℝ) + 1 := by simp [c]
  calc (T_mdb M d b : ℝ)
      ≤ ((M : ℝ) * (A : ℝ) - (c : ℝ) * ((A : ℝ) * ((A : ℝ) + 1) / 2)) / (b : ℝ) := hsum_le
    _ ≤ ((M : ℝ) ^ 2 / (2 * (c : ℝ))) / (b : ℝ) := div_le_div_of_nonneg_right hquad hbpos.le
    _ = (M : ℝ) ^ 2 / (2 * (b : ℝ) * ((d : ℝ) * (b : ℝ) + 1)) := by
        rw [hc_eq]; field_simp

lemma T_mdb_lower (M d b : ℕ) (hd : 1 ≤ d) (hb : 1 ≤ b) (hMb : b ≤ M) :
    (M : ℝ) ^ 2 / (2 * (b : ℝ) * ((d : ℝ) * (b : ℝ) + 1)) -
      (2 * ((d : ℝ) * (b : ℝ) + 1) + (M : ℝ) / 2) / (b : ℝ) -
      (M : ℝ) / ((d : ℝ) * (b : ℝ) + 1) ≤ (T_mdb M d b : ℝ) := by
  set c : ℕ := d * b + 1
  set A : ℕ := (M - b) / c
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by positivity : 0 < c)
  have hc_eq : (c : ℝ) = (d : ℝ) * (b : ℝ) + 1 := by simp [c]
  have hterm : ∀ a ∈ Finset.Icc 1 A,
      ((M : ℝ) - (c : ℝ) * (a : ℝ)) / (b : ℝ) - 1 ≤ (((M - a) / b - d * a : ℕ) : ℝ) := by
    intro a ha
    rw [Finset.mem_Icc] at ha
    have ha_mul : a * c ≤ M - b := (Nat.le_div_iff_mul_le (by positivity)).mp ha.2
    have hmain : (d * b + 1) * a + b ≤ M := by
      have : a * c = (d * b + 1) * a := by simp [c, mul_comm]
      omega
    have haM : a ≤ M := by
      have h1 : a ≤ (d * b + 1) * a := Nat.le_mul_of_pos_left a (by positivity)
      omega
    have hda_le : d * a ≤ (M - a) / b := by
      refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
      have : d * a * b + a ≤ M := by nlinarith
      omega
    rw [Nat.cast_sub hda_le, Nat.cast_mul]
    have hdiv_ge : ((M : ℝ) - (a : ℝ)) / (b : ℝ) - 1 ≤ (((M - a) / b : ℕ) : ℝ) := by
      have h1 : M - a < b * ((M - a) / b + 1) := by
        have := Nat.div_add_mod (M - a) b
        have := Nat.mod_lt (M - a) (by omega : 0 < b)
        linarith
      have h2 : ((M - a : ℕ) : ℝ) < (b : ℝ) * ((((M - a) / b : ℕ) : ℝ) + 1) := by exact_mod_cast h1
      rw [Nat.cast_sub haM] at h2
      rw [sub_le_iff_le_add, div_le_iff₀ hbpos]
      linarith
    rw [hc_eq]
    have : ((M : ℝ) - ((d : ℝ) * (b : ℝ) + 1) * (a : ℝ)) / (b : ℝ) =
        ((M : ℝ) - (a : ℝ)) / (b : ℝ) - (d : ℝ) * (a : ℝ) := by
      field_simp [hbpos.ne']; ring
    linarith
  have hsum_ge :
      ((M : ℝ) * (A : ℝ) - (c : ℝ) * ((A : ℝ) * ((A : ℝ) + 1) / 2)) / (b : ℝ) - (A : ℝ) ≤
        (T_mdb M d b : ℝ) := by
    unfold T_mdb
    rw [Nat.cast_sum]
    have h := Finset.sum_le_sum hterm
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one,
      Nat.add_sub_cancel, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
      Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel, ← Finset.mul_sum] at h
    have hsum_id : ∑ a ∈ Finset.Icc 1 A, (a : ℝ) = (A : ℝ) * ((A : ℝ) + 1) / 2 := by
      rw [← T_cast_real, ← sum_Icc_id A, Nat.cast_sum]
    rw [hsum_id, mul_comm (A : ℝ) (M : ℝ)] at h
    exact h
  have hAle : (c : ℝ) * (A : ℝ) ≤ (M : ℝ) := by
    have h1 : c * A ≤ M - b := Nat.mul_div_le (M - b) c
    have h2 : c * A ≤ M := le_trans h1 (Nat.sub_le M b)
    exact_mod_cast h2
  have hAge : (M : ℝ) - (c : ℝ) * (A : ℝ) ≤ 2 * (c : ℝ) := by
    have h1 : M - b < c * (A + 1) := by
      have hdm : c * A + (M - b) % c = M - b := Nat.div_add_mod (M - b) c
      have hml : (M - b) % c < c := Nat.mod_lt (M - b) (by positivity : 0 < c)
      nlinarith
    have h2 : ((M - b : ℕ) : ℝ) < (c : ℝ) * ((A : ℝ) + 1) := by exact_mod_cast h1
    rw [Nat.cast_sub hMb] at h2
    have hbc : (b : ℝ) ≤ (c : ℝ) := by
      have : b ≤ d * b + 1 := by nlinarith
      exact_mod_cast this
    linarith
  have hdiff_eq : (M : ℝ) ^ 2 / (2 * (c : ℝ)) -
      ((M : ℝ) * (A : ℝ) - (c : ℝ) * ((A : ℝ) * ((A : ℝ) + 1) / 2)) =
      ((M : ℝ) - (c : ℝ) * (A : ℝ)) ^ 2 / (2 * (c : ℝ)) + (c : ℝ) * (A : ℝ) / 2 := by
    field_simp [hcpos.ne']
    ring
  have hdiff_le : (M : ℝ) ^ 2 / (2 * (c : ℝ)) -
      ((M : ℝ) * (A : ℝ) - (c : ℝ) * ((A : ℝ) * ((A : ℝ) + 1) / 2)) ≤
      2 * (c : ℝ) + (M : ℝ) / 2 := by
    rw [hdiff_eq]
    have hsq : ((M : ℝ) - (c : ℝ) * (A : ℝ)) ^ 2 ≤ (2 * (c : ℝ)) ^ 2 := by
      exact pow_le_pow_left₀ (by linarith) hAge 2
    have h1 : ((M : ℝ) - (c : ℝ) * (A : ℝ)) ^ 2 / (2 * (c : ℝ)) ≤ 2 * (c : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have hAle_div : (A : ℝ) ≤ (M : ℝ) / (c : ℝ) := by
    rw [le_div_iff₀ hcpos]; linarith
  have hdiv_step : (M : ℝ) ^ 2 / (2 * (b : ℝ) * (c : ℝ)) -
      (2 * (c : ℝ) + (M : ℝ) / 2) / (b : ℝ) ≤
      ((M : ℝ) * (A : ℝ) - (c : ℝ) * ((A : ℝ) * ((A : ℝ) + 1) / 2)) / (b : ℝ) := by
    have := div_le_div_of_nonneg_right hdiff_le hbpos.le
    rw [sub_div] at this
    have heq : (M : ℝ) ^ 2 / (2 * (c : ℝ)) / (b : ℝ) = (M : ℝ) ^ 2 / (2 * (b : ℝ) * (c : ℝ)) := by
      field_simp
    linarith
  rw [← hc_eq]
  linarith

lemma summable_inv_succ_sq : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
  have h := summable_inv_sq.comp_injective Nat.succ_injective
  refine h.congr fun n => ?_
  simp [Nat.cast_succ]

noncomputable def lim2 (p : ℕ × ℕ) : ℝ :=
  (Nat.totient (p.1 + 1) : ℝ) /
    (2 * (((p.1 : ℝ) + 1) ^ 2) * ((p.2 : ℝ) + 1) * (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) + 1))

lemma lim2_nonneg (p : ℕ × ℕ) : 0 ≤ lim2 p := by
  unfold lim2; positivity

lemma lim2_le (p : ℕ × ℕ) :
    lim2 p ≤ ((1 : ℝ) / ((p.1 : ℝ) + 1) ^ 2) * ((1 : ℝ) / ((p.2 : ℝ) + 1) ^ 2) := by
  unfold lim2
  set d : ℝ := (p.1 : ℝ) + 1
  set b : ℝ := (p.2 : ℝ) + 1
  have hdpos : 0 < d := by positivity
  have hbpos : 0 < b := by positivity
  have hphi : (Nat.totient (p.1 + 1) : ℝ) ≤ d := by
    have h : ((Nat.totient (p.1 + 1) : ℕ) : ℝ) ≤ ((p.1 + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.totient_le (p.1 + 1)
    simpa [d, Nat.cast_succ] using h
  have hden1 : d * b ≤ d * b + 1 := by linarith
  have hden2 : d ^ 2 * b * (d * b) ≤ 2 * d ^ 2 * b * (d * b + 1) := by
    have h0 : 0 ≤ d ^ 2 * b := by positivity
    have h1 : d ^ 2 * b * (d * b) ≤ d ^ 2 * b * (d * b + 1) := mul_le_mul_of_nonneg_left hden1 h0
    have h2 : 0 ≤ d ^ 2 * b * (d * b + 1) := by positivity
    linarith
  calc (Nat.totient (p.1 + 1) : ℝ) / (2 * d ^ 2 * b * (d * b + 1))
      ≤ d / (d ^ 2 * b * (d * b)) :=
        div_le_div₀ hdpos.le hphi (by positivity) hden2
    _ = (1 / d ^ 2) * (1 / b ^ 2) := by
        field_simp [hdpos.ne', hbpos.ne']

lemma summable_lim2_snd (d₀ : ℕ) : Summable (fun b₀ : ℕ => lim2 (d₀, b₀)) := by
  refine (summable_inv_succ_sq.mul_left ((1 : ℝ) / ((d₀ : ℝ) + 1) ^ 2)).of_nonneg_of_le
    (fun b₀ => lim2_nonneg (d₀, b₀)) (fun b₀ => lim2_le (d₀, b₀))

lemma summable_lim2 : Summable lim2 := by
  have hnn : (0 : ℕ × ℕ → ℝ) ≤ lim2 := fun p => lim2_nonneg p
  rw [summable_prod_of_nonneg hnn]
  refine ⟨summable_lim2_snd, ?_⟩
  have hS : Summable (fun d₀ : ℕ =>
      ((1 : ℝ) / ((d₀ : ℝ) + 1) ^ 2) * (∑' b₀ : ℕ, (1 : ℝ) / ((b₀ : ℝ) + 1) ^ 2)) :=
    summable_inv_succ_sq.mul_right _
  refine hS.of_nonneg_of_le (fun d₀ => tsum_nonneg fun b₀ => lim2_nonneg (d₀, b₀)) fun d₀ => ?_
  calc ∑' b₀ : ℕ, lim2 (d₀, b₀)
      ≤ ∑' b₀ : ℕ, ((1 : ℝ) / ((d₀ : ℝ) + 1) ^ 2) * ((1 : ℝ) / ((b₀ : ℝ) + 1) ^ 2) :=
        (summable_lim2_snd d₀).tsum_le_tsum (fun b₀ => lim2_le (d₀, b₀))
          (summable_inv_succ_sq.mul_left _)
    _ = ((1 : ℝ) / ((d₀ : ℝ) + 1) ^ 2) * (∑' b₀ : ℕ, (1 : ℝ) / ((b₀ : ℝ) + 1) ^ 2) :=
        tsum_mul_left

lemma tendsto_S2_rpos :
    Tendsto (fun N : ℕ => (S2_rpos N : ℝ) / (N : ℝ) ^ 2)
      atTop (𝓝 ((1 / 2 : ℝ) *
        ∑' d : ℕ, (Nat.totient (d + 1) : ℝ) * dg (d + 1) / (((d : ℝ) + 1) ^ 2))) := by
  set f2 : ℕ → ℕ × ℕ → ℝ := fun N p =>
    (Nat.totient (p.1 + 1) : ℝ) * (T_mdb (N / (p.1 + 1)) (p.1 + 1) (p.2 + 1) : ℝ) / (N : ℝ) ^ 2
  have hlim2_sum : Summable lim2 := summable_lim2
  have hpt : ∀ p : ℕ × ℕ, Tendsto (fun N => f2 N p) atTop (𝓝 (lim2 p)) := by
    rintro ⟨d₀, b₀⟩
    set d := d₀ + 1
    set b := b₀ + 1
    have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
    have hbpos : (0 : ℝ) < (b : ℝ) := by positivity
    have hcpos : (0 : ℝ) < (d : ℝ) * (b : ℝ) + 1 := by positivity
    have hrat := tendsto_div_nat_div_self d (Nat.succ_pos d₀)
    have hhi : Tendsto (fun N : ℕ =>
        (Nat.totient d : ℝ) * (((N / d : ℕ) : ℝ) / (N : ℝ)) ^ 2 /
          (2 * (b : ℝ) * ((d : ℝ) * (b : ℝ) + 1)))
        atTop (𝓝 (lim2 (d₀, b₀))) := by
      have h := ((hrat.pow 2).const_mul (Nat.totient d : ℝ)).div_const
        (2 * (b : ℝ) * ((d : ℝ) * (b : ℝ) + 1))
      have heq : (Nat.totient d : ℝ) * (1 / (d : ℝ)) ^ 2 /
          (2 * (b : ℝ) * ((d : ℝ) * (b : ℝ) + 1)) = lim2 (d₀, b₀) := by
        simp only [lim2, d, b, Nat.cast_succ]
        field_simp [hdpos.ne', hbpos.ne', hcpos.ne']
      rwa [heq] at h
    have herr : Tendsto (fun N : ℕ =>
        (Nat.totient d : ℝ) *
          ((2 * ((d : ℝ) * (b : ℝ) + 1) + ((N / d : ℕ) : ℝ) / 2) / (b : ℝ) +
            ((N / d : ℕ) : ℝ) / ((d : ℝ) * (b : ℝ) + 1)) / (N : ℝ) ^ 2)
        atTop (𝓝 0) := by
      have hinv : Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
        tendsto_one_div_atTop_nhds_zero_nat
      have hinv2 : Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ) ^ 2) atTop (𝓝 0) := by
        simpa [one_div, inv_pow] using hinv.pow 2
      have hmn2 : Tendsto (fun N : ℕ => ((N / d : ℕ) : ℝ) / (N : ℝ) ^ 2) atTop (𝓝 0) := by
        have h := hrat.mul hinv
        rw [mul_zero] at h
        refine h.congr fun N => by ring
      have h1 : Tendsto (fun N : ℕ =>
          (Nat.totient d : ℝ) * (2 * ((d : ℝ) * (b : ℝ) + 1) / (b : ℝ)) * ((1 : ℝ) / (N : ℝ) ^ 2) +
          (Nat.totient d : ℝ) * (1 / (2 * (b : ℝ)) + 1 / ((d : ℝ) * (b : ℝ) + 1)) *
            (((N / d : ℕ) : ℝ) / (N : ℝ) ^ 2))
          atTop (𝓝 0) := by
        have ha := hinv2.const_mul ((Nat.totient d : ℝ) * (2 * ((d : ℝ) * (b : ℝ) + 1) / (b : ℝ)))
        have hb' := hmn2.const_mul ((Nat.totient d : ℝ) * (1 / (2 * (b : ℝ)) + 1 / ((d : ℝ) * (b : ℝ) + 1)))
        simpa using ha.add hb'
      refine h1.congr fun N => by ring
    have hlo : Tendsto (fun N : ℕ =>
        (Nat.totient d : ℝ) * (((N / d : ℕ) : ℝ) / (N : ℝ)) ^ 2 /
          (2 * (b : ℝ) * ((d : ℝ) * (b : ℝ) + 1)) -
        (Nat.totient d : ℝ) *
          ((2 * ((d : ℝ) * (b : ℝ) + 1) + ((N / d : ℕ) : ℝ) / 2) / (b : ℝ) +
            ((N / d : ℕ) : ℝ) / ((d : ℝ) * (b : ℝ) + 1)) / (N : ℝ) ^ 2)
        atTop (𝓝 (lim2 (d₀, b₀))) := by
      simpa using hhi.sub herr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (d * b)] with N hN
      have hMb : b ≤ N / d := (Nat.le_div_iff_mul_le (Nat.succ_pos d₀)).mpr (by rw [mul_comm]; exact hN)
      have hlow := T_mdb_lower (N / d) d b (Nat.succ_pos d₀) (Nat.succ_pos b₀) hMb
      simp only [f2]
      have hphi_nn : (0 : ℝ) ≤ (Nat.totient d : ℝ) := Nat.cast_nonneg _
      have hN2_nn : (0 : ℝ) ≤ (N : ℝ) ^ 2 := sq_nonneg _
      have h1 := mul_le_mul_of_nonneg_left hlow hphi_nn
      have h2 := div_le_div_of_nonneg_right h1 hN2_nn
      refine le_trans ?_ h2
      have hring : (Nat.totient d : ℝ) *
          (((N / d : ℕ) : ℝ) ^ 2 / (2 * (b : ℝ) * ((d : ℝ) * (b : ℝ) + 1)) -
            (2 * ((d : ℝ) * (b : ℝ) + 1) + ((N / d : ℕ) : ℝ) / 2) / (b : ℝ) -
            ((N / d : ℕ) : ℝ) / ((d : ℝ) * (b : ℝ) + 1)) / (N : ℝ) ^ 2 =
          (Nat.totient d : ℝ) * (((N / d : ℕ) : ℝ) / (N : ℝ)) ^ 2 /
            (2 * (b : ℝ) * ((d : ℝ) * (b : ℝ) + 1)) -
          (Nat.totient d : ℝ) *
            ((2 * ((d : ℝ) * (b : ℝ) + 1) + ((N / d : ℕ) : ℝ) / 2) / (b : ℝ) +
              ((N / d : ℕ) : ℝ) / ((d : ℝ) * (b : ℝ) + 1)) / (N : ℝ) ^ 2 := by
        ring
      exact le_of_eq hring.symm
    · filter_upwards [Filter.eventually_ge_atTop 1] with N _
      have hup := T_mdb_upper (N / d) d b (Nat.succ_pos d₀) (Nat.succ_pos b₀)
      simp only [f2]
      have h1 := mul_le_mul_of_nonneg_left hup (Nat.cast_nonneg (Nat.totient d))
      have h2 := div_le_div_of_nonneg_right h1 (sq_nonneg (N : ℝ))
      refine h2.trans (le_of_eq ?_)
      ring
  have hdom : ∀ᶠ N : ℕ in atTop, ∀ p : ℕ × ℕ, ‖f2 N p‖ ≤ lim2 p := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN p
    rcases p with ⟨d₀, b₀⟩
    set d := d₀ + 1
    set b := b₀ + 1
    simp only [f2, lim2]
    rw [Real.norm_of_nonneg (by positivity)]
    have hup := T_mdb_upper (N / d) d b (Nat.succ_pos d₀) (Nat.succ_pos b₀)
    have hMle : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
      have hdpos : (0 : ℝ) < (d : ℝ) := by positivity
      rw [le_div_iff₀ hdpos]
      exact_mod_cast (by simpa [mul_comm] using Nat.mul_div_le N d : (N / d) * d ≤ N)
    have hM2 : ((N / d : ℕ) : ℝ) ^ 2 ≤ ((N : ℝ) / (d : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hMle 2
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    calc (Nat.totient d : ℝ) * (T_mdb (N / d) d b : ℝ) / (N : ℝ) ^ 2
        ≤ (Nat.totient d : ℝ) * (((N / d : ℕ) : ℝ) ^ 2 / (2 * (b : ℝ) * ((d : ℝ) * (b : ℝ) + 1))) /
            (N : ℝ) ^ 2 := by gcongr
      _ ≤ (Nat.totient d : ℝ) * (((N : ℝ) / (d : ℝ)) ^ 2 / (2 * (b : ℝ) * ((d : ℝ) * (b : ℝ) + 1))) /
            (N : ℝ) ^ 2 := by gcongr
      _ = (Nat.totient d : ℝ) /
            (2 * (((d₀ : ℝ) + 1) ^ 2) * ((b₀ : ℝ) + 1) * (((d₀ : ℝ) + 1) * ((b₀ : ℝ) + 1) + 1)) := by
          simp only [d, b, Nat.cast_succ]
          field_simp [hNpos.ne']
  have htannery := tendsto_tsum_of_dominated_convergence hlim2_sum hpt hdom
  have htsum_lim : ∑' p : ℕ × ℕ, lim2 p =
      (1 / 2 : ℝ) * ∑' d : ℕ, (Nat.totient (d + 1) : ℝ) * dg (d + 1) / (((d : ℝ) + 1) ^ 2) := by
    rw [hlim2_sum.tsum_prod' summable_lim2_snd, ← tsum_mul_left]
    refine tsum_congr fun d₀ => ?_
    unfold dg
    rw [← tsum_mul_left, ← tsum_div_const, ← tsum_mul_left]
    refine tsum_congr fun b₀ => ?_
    simp only [lim2, Nat.cast_succ]
    field_simp
  rw [htsum_lim] at htannery
  refine htannery.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N _
  have hsupp : ∀ p ∉ Finset.range N ×ˢ Finset.range N, f2 N p = 0 := by
    rintro ⟨d₀, b₀⟩ hp
    simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hp
    simp only [f2]
    rcases hp with hd | hb
    · have hdiv0 : N / (d₀ + 1) = 0 := Nat.div_eq_of_lt (by omega)
      simp [hdiv0, T_mdb]
    · have hle : N / (d₀ + 1) ≤ b₀ + 1 := by
        have := Nat.div_le_self N (d₀ + 1)
        omega
      have hsub0 : N / (d₀ + 1) - (b₀ + 1) = 0 := Nat.sub_eq_zero_of_le hle
      simp [T_mdb, hsub0]
  rw [tsum_eq_sum hsupp, Finset.sum_product]
  unfold S2_rpos
  rw [Nat.cast_sum, Finset.sum_div]
  have hreindex : ∑ d ∈ Finset.Icc 1 N,
      ((Nat.totient d * ∑ b ∈ Finset.Icc 1 (N / d), T_mdb (N / d) d b : ℕ) : ℝ) / (N : ℝ) ^ 2 =
      ∑ d₀ ∈ Finset.range N,
        ((Nat.totient (d₀ + 1) * ∑ b ∈ Finset.Icc 1 (N / (d₀ + 1)), T_mdb (N / (d₀ + 1)) (d₀ + 1) b : ℕ) : ℝ) /
          (N : ℝ) ^ 2 := by
    refine (Finset.sum_bij (fun d₀ _ => d₀ + 1) ?_ ?_ ?_ (fun _ _ => rfl)).symm
    · intro d₀ hd₀
      rw [Finset.mem_range] at hd₀
      rw [Finset.mem_Icc]; omega
    · intro a _ b _ h; omega
    · intro d hd
      rw [Finset.mem_Icc] at hd
      exact ⟨d - 1, Finset.mem_range.mpr (by omega), by omega⟩
  rw [hreindex]
  refine Finset.sum_congr rfl fun d₀ hd₀ => ?_
  rw [Finset.mem_range] at hd₀
  have hinner : ∑ b₀ ∈ Finset.range N, f2 N (d₀, b₀) =
      ∑ b₀ ∈ Finset.range (N / (d₀ + 1)), f2 N (d₀, b₀) := by
    refine (Finset.sum_subset (Finset.range_mono (Nat.div_le_self N (d₀ + 1))) ?_).symm
    intro b₀ _ hbnot
    rw [Finset.mem_range, not_lt] at hbnot
    have hsub0 : N / (d₀ + 1) - (b₀ + 1) = 0 := Nat.sub_eq_zero_of_le (by omega)
    simp [f2, T_mdb, hsub0]
  rw [hinner]
  push_cast
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_bij (fun b₀ _ => b₀ + 1) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro b₀ hb₀
    rw [Finset.mem_range] at hb₀
    rw [Finset.mem_Icc]; omega
  · intro x _ y _ h; omega
  · intro b hb
    rw [Finset.mem_Icc] at hb
    exact ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩

/-! ### Section 7: Combining all pieces -/

theorem main_proof :
    Asymptotics.IsLittleO Filter.atTop
      (fun n : ℕ => ((∑ k ∈ Finset.Icc 1 n, a k : ℤ) : ℝ)
        - (3 / Real.pi ^ 2) * (n : ℝ) ^ 2 * Real.log n - C * (n : ℝ) ^ 2)
      (fun n : ℕ => (n : ℝ) ^ 2) := by
  rw [Asymptotics.isLittleO_iff_tendsto']
  · have hcomb : Tendsto (fun n : ℕ =>
        ((S1 n : ℝ) / (n : ℝ) ^ 2 - (3 / Real.pi ^ 2) * Real.log (n : ℝ)) -
        (S2_r0 n : ℝ) / (n : ℝ) ^ 2 -
        (S2_rpos n : ℝ) / (n : ℝ) ^ 2 - C)
        atTop (𝓝 0) := by
      have h := ((tendsto_S1.sub tendsto_S2_r0).sub tendsto_S2_rpos).sub (tendsto_const_nhds (x := C))
      have hC0 : (3 / Real.pi ^ 2) * (-1 / 2 + 2 * Real.eulerMascheroniConstant
            - 6 * (deriv riemannZeta (2 : ℂ)).re / Real.pi ^ 2)
          - Real.pi ^ 2 / 12
          - (1 / 2) * ∑' d : ℕ, (Nat.totient (d + 1) : ℝ) * dg (d + 1) / (((d : ℝ) + 1) ^ 2)
          - C = 0 := by
        unfold C; ring
      rwa [hC0] at h
    refine hcomb.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hsum_cast : ((∑ k ∈ Finset.Icc 1 n, a k : ℤ) : ℝ) =
        (S1 n : ℝ) - (S2_r0 n : ℝ) - (S2_rpos n : ℝ) := by
      have h1 : ((∑ k ∈ Finset.Icc 1 n, a k : ℤ) : ℝ) = (S1 n : ℝ) - (S2 n : ℝ) := by
        exact_mod_cast sum_a_eq_S1_sub_S2 n
      have h2 : (S2 n : ℝ) = (S2_r0 n : ℝ) + (S2_rpos n : ℝ) := by
        exact_mod_cast S2_eq_add n
      linarith
    rw [hsum_cast]
    field_simp [hn0]
    ring
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn hzero
    have : (0 : ℝ) < (n : ℝ) ^ 2 := by
      have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      positivity
    linarith

end OMA.A400361Proof

open OMA.A400361Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a400361.main :=
  main_proof
