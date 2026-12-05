import OMAStatements.S_mo_326427
import Mathlib

open OMA.S_mo_326427 MvPolynomial

namespace OMA.S_mo_326427.Proof

private def expVal (B : ℕ) {n : ℕ} (d : Fin n →₀ ℕ) : ℕ :=
  ∑ i : Fin n, d i * B ^ (i : ℕ)

private lemma sum_digits_lt (B : ℕ) :
    ∀ k : ℕ, ∀ f : ℕ → ℕ, (∀ j < k, f j < B) →
      ∑ j ∈ Finset.range k, f j * B ^ j < B ^ k
  | 0, _, _ => by simp
  | k + 1, f, hf => by
    rw [Finset.sum_range_succ, pow_succ']
    have h1 : ∑ j ∈ Finset.range k, f j * B ^ j < B ^ k :=
      sum_digits_lt B k f fun j hj => hf j (Nat.lt_succ_of_lt hj)
    have h2 : f k + 1 ≤ B := hf k (Nat.lt_succ_self k)
    have h3 : (f k + 1) * B ^ k ≤ B * B ^ k := Nat.mul_le_mul_right _ h2
    linarith

private lemma digits_inj (B : ℕ) :
    ∀ k : ℕ, ∀ f g : ℕ → ℕ,
      (∀ j < k, f j < B) → (∀ j < k, g j < B) →
      ∑ j ∈ Finset.range k, f j * B ^ j = ∑ j ∈ Finset.range k, g j * B ^ j →
      ∀ j < k, f j = g j
  | 0, _, _, _, _, _, _, hj => by omega
  | k + 1, f, g, hf, hg, hsum, j, hj => by
    rw [Finset.sum_range_succ, Finset.sum_range_succ] at hsum
    have hsf : ∑ x ∈ Finset.range k, f x * B ^ x < B ^ k :=
      sum_digits_lt B k f fun i hi => hf i (Nat.lt_succ_of_lt hi)
    have hsg : ∑ x ∈ Finset.range k, g x * B ^ x < B ^ k :=
      sum_digits_lt B k g fun i hi => hg i (Nat.lt_succ_of_lt hi)
    have hfk : f k = g k := by
      rcases lt_trichotomy (f k) (g k) with hlt | heq | hgt
      · have hle : (f k + 1) * B ^ k ≤ g k * B ^ k := Nat.mul_le_mul_right _ hlt
        rw [add_mul, one_mul] at hle
        omega
      · exact heq
      · have hle : (g k + 1) * B ^ k ≤ f k * B ^ k := Nat.mul_le_mul_right _ hgt
        rw [add_mul, one_mul] at hle
        omega
    have hsum' : ∑ i ∈ Finset.range k, f i * B ^ i = ∑ i ∈ Finset.range k, g i * B ^ i := by
      rw [hfk] at hsum
      omega
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact digits_inj B k f g (fun i hi => hf i (Nat.lt_succ_of_lt hi))
        (fun i hi => hg i (Nat.lt_succ_of_lt hi)) hsum' j hlt
    · exact hfk

private lemma expVal_inj {n B : ℕ} {d₁ d₂ : Fin n →₀ ℕ}
    (h₁ : ∀ i, d₁ i < B) (h₂ : ∀ i, d₂ i < B) (heq : expVal B d₁ = expVal B d₂) :
    d₁ = d₂ := by
  let f : ℕ → ℕ := fun j => if h : j < n then d₁ ⟨j, h⟩ else 0
  let g : ℕ → ℕ := fun j => if h : j < n then d₂ ⟨j, h⟩ else 0
  have hf : ∀ j < n, f j < B := fun j hj => by simp [f, hj, h₁]
  have hg : ∀ j < n, g j < B := fun j hj => by simp [g, hj, h₂]
  have hsum : ∑ j ∈ Finset.range n, f j * B ^ j = ∑ j ∈ Finset.range n, g j * B ^ j := by
    have hconv : ∀ d : Fin n →₀ ℕ,
        expVal B d = ∑ j ∈ Finset.range n, (if h : j < n then d ⟨j, h⟩ else 0) * B ^ j := by
      intro d
      unfold expVal
      rw [← Fin.sum_univ_eq_sum_range (fun j => (if h : j < n then d ⟨j, h⟩ else 0) * B ^ j) n]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [i.2]
    simpa [f, g, hconv] using heq
  ext i
  have hi := digits_inj B n f g hf hg hsum i.1 i.2
  simpa [f, g, i.2] using hi

private lemma two_mul_geom_sum_add_one (H E : ℕ) :
    2 * (∑ k ∈ Finset.range E, H * (2 * H + 1) ^ k) + 1 = (2 * H + 1) ^ E := by
  induction E with
  | zero => simp
  | succ E ih =>
    rw [Finset.sum_range_succ, mul_add, pow_succ']
    linarith

private lemma geom_sum_lt (H E : ℕ) :
    ∑ k ∈ Finset.range E, H * (2 * H + 1) ^ k < (2 * H + 1) ^ E := by
  have h := two_mul_geom_sum_add_one H E
  omega

private lemma admissible_one {n m H : ℕ} (hH : 1 ≤ H) :
    Admissible m H (1 : MvPolynomial (Fin n) ℤ) := by
  refine ⟨one_ne_zero, ?_, ?_⟩
  · simp
  · intro d
    rw [MvPolynomial.coeff_one]
    split_ifs <;> simp [hH]

private lemma one_mem_values {n m H : ℕ} (hH : 1 ≤ H) (a : Fin n → ℂ) :
    (1 : ℝ) ∈ Values m H a :=
  ⟨1, admissible_one hH, by simp⟩

private lemma eval_aInt_ne_zero {n m H : ℕ} {p : MvPolynomial (Fin n) ℤ}
    (hp : Admissible m H p) :
    p.eval (fun i : Fin n => ((2 * H + 1 : ℕ) : ℤ) ^ ((m + 1) ^ (i : ℕ))) ≠ 0 := by
  set B : ℕ := m + 1
  set R : ℕ := 2 * H + 1
  set aInt : Fin n → ℤ := fun i => (R : ℤ) ^ (B ^ (i : ℕ))
  have hdeg : ∀ d ∈ p.support, ∀ i : Fin n, d i < B := by
    intro d hd i
    have h1 : d i ≤ d.sum (fun _ e => e) := by
      by_cases hi : i ∈ d.support
      · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
      · rw [Finsupp.notMem_support_iff.mp hi]
        exact Nat.zero_le _
    have h2 : d.sum (fun _ e => e) ≤ p.totalDegree := MvPolynomial.le_totalDegree hd
    have h3 : p.totalDegree ≤ m := hp.2.1
    omega
  have hterm : ∀ d : Fin n →₀ ℕ,
      (∏ i : Fin n, (aInt i) ^ (d i)) = (R : ℤ) ^ (expVal B d) := by
    intro d
    calc
      ∏ i : Fin n, ((R : ℤ) ^ (B ^ (i : ℕ))) ^ (d i)
          = ∏ i : Fin n, (R : ℤ) ^ (d i * B ^ (i : ℕ)) := by
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [← pow_mul, mul_comm]
      _ = (R : ℤ) ^ (expVal B d) := by
            rw [Finset.prod_pow_eq_pow_sum]
            rfl
  have heval : p.eval aInt = ∑ d ∈ p.support, p.coeff d * (R : ℤ) ^ (expVal B d) := by
    rw [MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hterm d]
  have hne : p.support.Nonempty := MvPolynomial.support_nonempty.2 hp.1
  obtain ⟨d₀, hd₀, hmax⟩ := p.support.exists_max_image (expVal B) hne
  have hsplit : p.eval aInt =
      p.coeff d₀ * (R : ℤ) ^ (expVal B d₀) +
        ∑ d ∈ p.support.erase d₀, p.coeff d * (R : ℤ) ^ (expVal B d) := by
    rw [heval, ← Finset.add_sum_erase _ _ hd₀]
  set lead : ℤ := p.coeff d₀ * (R : ℤ) ^ (expVal B d₀)
  set rest : ℤ := ∑ d ∈ p.support.erase d₀, p.coeff d * (R : ℤ) ^ (expVal B d)
  have hlead : ((R ^ (expVal B d₀) : ℕ) : ℤ) ≤ |lead| := by
    have hc : (1 : ℤ) ≤ |p.coeff d₀| := by
      have hne0 : p.coeff d₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hd₀
      rcases le_or_gt 0 (p.coeff d₀) with h | h
      · rw [abs_of_nonneg h]; omega
      · rw [abs_of_neg h]; omega
    have hRpos : (0 : ℤ) ≤ (R : ℤ) ^ (expVal B d₀) := by positivity
    calc
      ((R ^ (expVal B d₀) : ℕ) : ℤ)
          = 1 * (R : ℤ) ^ (expVal B d₀) := by simp
      _ ≤ |p.coeff d₀| * (R : ℤ) ^ (expVal B d₀) :=
            mul_le_mul_of_nonneg_right hc hRpos
      _ = |lead| := by
            simp [lead, abs_mul, abs_of_nonneg hRpos]
  have hrest_le :
      |rest| ≤ ((∑ d ∈ p.support.erase d₀, H * R ^ (expVal B d) : ℕ) : ℤ) := by
    calc
      |rest| ≤ ∑ d ∈ p.support.erase d₀, |p.coeff d * (R : ℤ) ^ (expVal B d)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ p.support.erase d₀, (H : ℤ) * (R : ℤ) ^ (expVal B d) := by
            refine Finset.sum_le_sum fun d _ => ?_
            have hRpos : (0 : ℤ) ≤ (R : ℤ) ^ (expVal B d) := by positivity
            rw [abs_mul, abs_of_nonneg hRpos]
            have hcoeff : |p.coeff d| ≤ (H : ℤ) := by
              have hna := hp.2.2 d
              rw [abs_le]
              omega
            exact mul_le_mul_of_nonneg_right hcoeff hRpos
      _ = ((∑ d ∈ p.support.erase d₀, H * R ^ (expVal B d) : ℕ) : ℤ) := by
            push_cast
            rfl
  have hinj : Set.InjOn (expVal B) (p.support.erase d₀ : Set (Fin n →₀ ℕ)) := by
    intro d₁ hd₁ d₂ hd₂ heq
    exact expVal_inj (hdeg d₁ (Finset.mem_of_mem_erase hd₁))
      (hdeg d₂ (Finset.mem_of_mem_erase hd₂)) heq
  have hsub : (p.support.erase d₀).image (expVal B) ⊆ Finset.range (expVal B d₀) := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨d, hd, rfl⟩
    rw [Finset.mem_range]
    have hd_supp : d ∈ p.support := Finset.mem_of_mem_erase hd
    have hd_ne : d ≠ d₀ := Finset.ne_of_mem_erase hd
    have hle : expVal B d ≤ expVal B d₀ := hmax d hd_supp
    have hne_exp : expVal B d ≠ expVal B d₀ := fun heq =>
      hd_ne (expVal_inj (hdeg d hd_supp) (hdeg d₀ hd₀) heq)
    omega
  have hnat_lt :
      ∑ d ∈ p.support.erase d₀, H * R ^ (expVal B d) < R ^ (expVal B d₀) := by
    calc
      ∑ d ∈ p.support.erase d₀, H * R ^ (expVal B d)
          = ∑ k ∈ (p.support.erase d₀).image (expVal B), H * R ^ k := by
            rw [Finset.sum_image (fun d₁ hd₁ d₂ hd₂ heq => hinj hd₁ hd₂ heq)]
      _ ≤ ∑ k ∈ Finset.range (expVal B d₀), H * R ^ k :=
            Finset.sum_le_sum_of_subset hsub
      _ < R ^ (expVal B d₀) := geom_sum_lt H (expVal B d₀)
  have hrest_lt : |rest| < |lead| := by
    have hcast : ((∑ d ∈ p.support.erase d₀, H * R ^ (expVal B d) : ℕ) : ℤ) <
        ((R ^ (expVal B d₀) : ℕ) : ℤ) := Nat.cast_lt.mpr hnat_lt
    linarith
  intro hzero
  rw [hsplit] at hzero
  have hreq : rest = -lead := by linarith
  rw [hreq, abs_neg] at hrest_lt
  exact lt_irrefl _ hrest_lt

end OMA.S_mo_326427.Proof

theorem OMA.solution : type_of% @OMA.S_mo_326427.main := by
  intro n m H hH
  refine ⟨?_, ?_⟩
  · set aInt : Fin n → ℤ := fun i => ((2 * H + 1 : ℕ) : ℤ) ^ ((m + 1) ^ (i : ℕ))
    set a : Fin n → ℂ := fun i => (aInt i : ℂ)
    refine ⟨a, OMA.S_mo_326427.Proof.one_mem_values hH a, ?_⟩
    rintro v ⟨p, hp, rfl⟩
    have heval : p.eval₂ (Int.castRingHom ℂ) a = ((p.eval aInt : ℤ) : ℂ) := by
      have h := MvPolynomial.hom_eval₂ p (RingHom.id ℤ) (Int.castRingHom ℂ) aInt
      rw [RingHom.comp_id] at h
      exact h.symm
    rw [heval, Complex.norm_intCast]
    have hne : p.eval aInt ≠ 0 := OMA.S_mo_326427.Proof.eval_aInt_ne_zero hp
    have habs : (1 : ℤ) ≤ |p.eval aInt| := by
      rcases le_or_gt 0 (p.eval aInt) with h | h
      · rw [abs_of_nonneg h]; omega
      · rw [abs_of_neg h]; omega
    exact_mod_cast habs
  · rintro v ⟨a, ha⟩
    exact ha.2 (OMA.S_mo_326427.Proof.one_mem_values hH a)
