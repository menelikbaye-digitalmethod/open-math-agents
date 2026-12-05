import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R3_H2_R1_H2_R1

import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic

theorem m1_no_pos_ap {S : Finset ℕ} {k : ℕ} (hk : 1 < k)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) :
    ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S := by
  rintro ⟨a, d, hd, ha⟩
  let f : ℕ → ℕ := fun i => a + i * d
  let U := (Finset.range k).image f
  have hinj : Function.Injective f := by
    intro i j hij
    exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
  have hcard : ENat.card (U : Set ℕ) = (k : ℕ∞) := by
    simp [U, Finset.card_image_of_injective _ hinj]
  have hsub : (U : Set ℕ) ⊆ (S : Set ℕ) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact ha i (Finset.mem_range.mp hi)
  have hterms : (U : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      refine ⟨i, ?_, ?_⟩
      · exact_mod_cast Finset.mem_range.mp hi
      · simp [f]
    · rintro ⟨i, hi, rfl⟩
      apply Finset.mem_image.mpr
      refine ⟨i, Finset.mem_range.mpr ?_, ?_⟩
      · exact_mod_cast hi
      · simp [f]
  have hle := hf (U : Set ℕ) hsub ⟨a, d, hcard, hterms⟩
  have : k ≤ 1 := by exact_mod_cast hle
  omega


theorem m1_extremizer (k N : ℕ) : ∃ A : Finset ℕ,
    A ⊆ Finset.Icc 1 N ∧ (A : Set ℕ).IsAPOfLengthFree k ∧
    A.card = Set.IsAPOfLengthFree.maxCard k N := by
  classical
  let C : Set ℕ := {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N)
    (_ : (S : Set ℕ).IsAPOfLengthFree k)}
  have hz : 0 ∈ C := by
    refine ⟨∅, Finset.empty_subset _, ?_, rfl⟩
    intro T hT hP
    have hT' : T ⊆ (∅ : Set ℕ) := by simpa using hT
    have he : T = ∅ := Set.subset_empty_iff.mp hT'
    have hk0 : (k : ℕ∞) = 0 := by simpa [he] using hP.card.symm
    rw [hk0]
    norm_num
  have hb : BddAbove C := by
    refine ⟨N, ?_⟩
    rintro c ⟨A,hA,_,rfl⟩
    simpa using Finset.card_le_card hA
  obtain ⟨A,hA,hf,hc⟩ := Nat.sSup_mem ⟨0,hz⟩ hb
  exact ⟨A,hA,hf,hc⟩


theorem m1_prime_half_embed (k N p : ℕ) (hk : 1 < k) (hN : 0 < N)
    (hp : 2 * N ≤ p) (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) :
    ∃ E : Finset (ZMod p), E.card = S.card ∧
      ¬ ∃ a d : ZMod p, d ≠ 0 ∧
        ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E := by
  classical
  letI : NeZero (p) := ⟨by omega⟩
  have hinj {u v : ℕ} (hu : u < p) (hv : v < p)
      (he : (u : ZMod (p)) = (v : ZMod (p))) : u = v := by
    have hh := (ZMod.natCast_eq_natCast_iff' u v (p)).mp he
    simpa only [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] using hh
  let A := S.image (fun x => ((x - 1 : ℕ) : ZMod (p)))
  have hcard : A.card = S.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy he
    have hxI := Finset.mem_Icc.mp (hS hx)
    have hyI := Finset.mem_Icc.mp (hS hy)
    have he' := hinj (by omega) (by omega) he
    omega
  refine ⟨A, hcard, ?_⟩
  rintro ⟨a, g, hg, hall⟩
  have hchoose : ∀ i : ℕ, ∃ x : ℕ, i < k →
      x ∈ S ∧ ((x - 1 : ℕ) : ZMod p) = a + (i : ZMod p) * g := by
    intro i
    by_cases hi : i < k
    · obtain ⟨x, hx, he⟩ := Finset.mem_image.mp (hall i hi)
      exact ⟨x, fun _ => ⟨hx, he⟩⟩
    · exact ⟨0, fun h => False.elim (hi h)⟩
  choose x hx using hchoose
  let y : ℕ → ℕ := fun i => x i - 1
  have hys : ∀ i < k, y i + 1 ∈ S := by
    intro i hi
    have hxi : 1 ≤ x i := (Finset.mem_Icc.mp (hS (hx i hi).1)).1
    dsimp only [y]
    rw [Nat.sub_add_cancel hxi]
    exact (hx i hi).1
  have hybound : ∀ i < k, y i < N := by
    intro i hi
    have hxi := Finset.mem_Icc.mp (hS (hx i hi).1)
    dsimp only [y]
    omega
  have hycast : ∀ i < k, (y i : ZMod p) = a + (i : ZMod p) * g :=
    fun i hi => (hx i hi).2
  have hrec (i : ℕ) (hi : i + 2 < k) : y i + y (i + 2) = 2 * y (i + 1) := by
    apply hinj
      (by have h0 := hybound i (by omega); have h2 := hybound (i + 2) hi; omega)
      (by have h1 := hybound (i + 1) (by omega); omega)
    push_cast
    rw [hycast i (by omega), hycast (i + 2) hi, hycast (i + 1) (by omega)]
    push_cast
    ring
  have hy01 : y 0 ≠ y 1 := by
    intro h
    have hc := congrArg (fun z : ℕ => (z : ZMod p)) h
    rw [hycast 0 (by omega), hycast 1 hk] at hc
    have he : a + g = a + 0 := by simpa using hc.symm
    exact hg (add_left_cancel he)
  have hlin : ∀ i < k, (y i : ℤ) =
      (y 0 : ℤ) + (i : ℤ) * ((y 1 : ℤ) - (y 0 : ℤ)) := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      by_cases hi0 : i = 0
      · subst i
        ring
      by_cases hi1 : i = 1
      · subst i
        ring
      obtain ⟨n, rfl⟩ : ∃ n, i = n + 2 := ⟨i - 2, by omega⟩
      have h0 := ih n (by omega) (by omega)
      have h1 := ih (n + 1) (by omega) (by omega)
      have hr : (y n : ℤ) + (y (n + 2) : ℤ) = 2 * (y (n + 1) : ℤ) := by
        exact_mod_cast hrec n hi
      push_cast at h1 ⊢
      nlinarith only [h0, h1, hr]
  rcases lt_or_gt_of_ne hy01 with hlt | hgt
  · apply m1_no_pos_ap hk hf
    refine ⟨y 0 + 1, y 1 - y 0, Nat.sub_pos_of_lt hlt, ?_⟩
    intro i hi
    have hh := hlin i hi
    have hs : ((y 1 - y 0 : ℕ) : ℤ) = (y 1 : ℤ) - (y 0 : ℤ) :=
      Nat.cast_sub hlt.le
    have he : (y 0 : ℤ) + 1 + (i : ℤ) * ((y 1 - y 0 : ℕ) : ℤ) =
        (y i : ℤ) + 1 := by
      rw [hs]
      linarith only [hh]
    have he' : y 0 + 1 + i * (y 1 - y 0) = y i + 1 := by exact_mod_cast he
    rw [he']
    exact hys i hi
  · apply m1_no_pos_ap hk hf
    refine ⟨y (k - 1) + 1, y 0 - y 1, Nat.sub_pos_of_lt hgt, ?_⟩
    intro i hi
    have hlast := hlin (k - 1) (by omega)
    have hval := hlin (k - 1 - i) (by omega)
    have hindex : ((k - 1 - i : ℕ) : ℤ) =
        ((k - 1 : ℕ) : ℤ) - (i : ℤ) := Nat.cast_sub (by omega)
    rw [hindex] at hval
    have hs : ((y 0 - y 1 : ℕ) : ℤ) = (y 0 : ℤ) - (y 1 : ℤ) :=
      Nat.cast_sub hgt.le
    have he : (y (k - 1) : ℤ) + 1 + (i : ℤ) * ((y 0 - y 1 : ℕ) : ℤ) =
        (y (k - 1 - i) : ℤ) + 1 := by
      rw [hs]
      nlinarith only [hlast, hval]
    have he' : y (k - 1) + 1 + i * (y 0 - y 1) = y (k - 1 - i) + 1 := by
      exact_mod_cast he
    rw [he']
    exact hys (k - 1 - i) (by omega)

theorem m1_dyadic_prime_embedding :
    ∀ k j : ℕ, 4 ≤ k → 1 ≤ j →
      ∃ p : ℕ, p.Prime ∧ 2 ^ (j + 1) < p ∧ p ≤ 2 ^ (j + 2) ∧
        ∃ E : Finset (ZMod p), E.card = Erdos142.r k (2 ^ j) ∧
          ¬ ∃ a d : ZMod p, d ≠ 0 ∧
            ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E := by
  intro k j hk _hj
  let N : ℕ := 2 ^ j
  have hN : 0 < N := by dsimp only [N]; positivity
  obtain ⟨p, hp, hlo, hhi⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  obtain ⟨S, hS, hf, hSc⟩ := m1_extremizer k N
  obtain ⟨E, hEc, hEf⟩ := m1_prime_half_embed k N p (by omega) hN hlo.le S hS hf
  have hpow1 : 2 ^ (j + 1) = 2 * N := by dsimp only [N]; rw [pow_succ]; ring
  have hpow2 : 2 ^ (j + 2) = 4 * N := by
    dsimp only [N]
    rw [pow_add]
    norm_num
    ring
  refine ⟨p, hp, ?_, ?_, E, ?_, hEf⟩
  · rw [hpow1]
    exact hlo
  · rw [hpow2]
    omega
  · change E.card = Set.IsAPOfLengthFree.maxCard k N
    exact hEc.trans hSc
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R3_H2_R1_H2_R1.H1 := by
  exact m1_dyadic_prime_embedding
