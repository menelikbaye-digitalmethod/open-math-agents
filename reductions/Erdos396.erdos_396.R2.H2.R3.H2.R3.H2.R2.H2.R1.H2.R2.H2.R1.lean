import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R1_H2_R2

/-!
The reduction separates the size condition on relevant prime factors from
the digit tests at positions two and higher. A finite set of bases can be
handled by counting residue classes.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R1_H2_R2_H2_R1

open Finset
open scoped BigOperators

private theorem cancel_nat {a b c : ℕ} (hc : 0 < c)
    (h : a * c ≤ b * c) : a ≤ b := by
  by_contra! h'
  exact (not_lt_of_ge h) (Nat.mul_lt_mul_of_pos_right h' hc)

private theorem missing_digit_residues (p : ℕ) (hp : 0 < p) (d : ℕ) :
    ∃ C : Finset ℕ, C.card ≤ (p - 1) ^ d ∧
      ∀ a : ℕ, (∀ r < d, a / p ^ r % p < p - 1) → a % p ^ d ∈ C := by
  induction d with
  | zero =>
      refine ⟨{0}, by simp, ?_⟩
      intro a _
      simpa only [pow_zero, Finset.mem_singleton] using (Nat.mod_one a)
  | succ d ih =>
      obtain ⟨C, hC, hres⟩ := ih
      let F := ((range (p - 1)).product C).image
        (fun z : ℕ × ℕ => z.1 + p * z.2)
      refine ⟨F, ?_, ?_⟩
      · calc
          F.card ≤ ((range (p - 1)).product C).card := Finset.card_image_le
          _ = (p - 1) * C.card := by simp
          _ ≤ (p - 1) * (p - 1) ^ d := Nat.mul_le_mul_left _ hC
          _ = (p - 1) ^ (d + 1) := by rw [pow_succ']
      · intro a ha
        have hunit : a % p < p - 1 := by
          simpa using ha 0 (Nat.zero_lt_succ d)
        have hquot : ∀ r < d, (a / p) / p ^ r % p < p - 1 := by
          intro r hr
          rw [Nat.div_div_eq_div_mul, ← pow_succ']
          exact ha (r + 1) (by omega)
        let b := a % p + p * (a / p % p ^ d)
        have hb : b < p ^ (d + 1) := by
          have h₁ := Nat.mod_lt a hp
          have h₂ := Nat.mod_lt (a / p) (pow_pos hp d)
          have h₃ : p * (a / p % p ^ d + 1) ≤ p * p ^ d :=
            Nat.mul_le_mul_left p (by omega)
          rw [Nat.mul_add, Nat.mul_one] at h₃
          rw [pow_succ']
          dsimp [b]
          omega
        have hdecomp : a = b + p ^ (d + 1) * (a / p / p ^ d) := by
          calc
            a = a % p + p * (a / p) := (Nat.mod_add_div a p).symm
            _ = a % p + p * (a / p % p ^ d + p ^ d * (a / p / p ^ d)) :=
              congrArg (fun q : ℕ => a % p + p * q)
                (Nat.mod_add_div (a / p) (p ^ d)).symm
            _ = _ := by
              rw [pow_succ']
              dsimp [b]
              ring
        have hz : (p ^ (d + 1) * (a / p / p ^ d)) % p ^ (d + 1) = 0 :=
          Nat.mod_eq_zero_of_dvd ⟨_, rfl⟩
        have hmod : a % p ^ (d + 1) = b := by
          calc
            a % p ^ (d + 1) =
                (b + p ^ (d + 1) * (a / p / p ^ d)) % p ^ (d + 1) :=
              congrArg (fun x : ℕ => x % p ^ (d + 1)) hdecomp
            _ = b := by
              rw [Nat.add_mod, hz, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hb]
        exact Finset.mem_image.mpr
          ⟨(a % p, a / p % p ^ d),
            Finset.mem_product.mpr ⟨Finset.mem_range.mpr hunit, hres _ hquot⟩,
            hmod.symm⟩

private theorem missing_digit_bound (p : ℕ) (hp : 0 < p) (d : ℕ) :
    (p + d) * (p - 1) ^ d ≤ p * p ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
      have hstep : (p + (d + 1)) * (p - 1) ≤ (p + d) * p := by
        calc
          _ = (p + d) * (p - 1) + (p - 1) := by ring
          _ ≤ (p + d) * (p - 1) + (p + d) :=
            Nat.add_le_add_left (by omega) _
          _ = _ := by
            have hsucc : (p - 1).succ = p := by omega
            rw [← Nat.mul_succ, hsucc]
      calc
        (p + (d + 1)) * (p - 1) ^ (d + 1) =
            ((p + (d + 1)) * (p - 1)) * (p - 1) ^ d := by
              rw [pow_succ']
              ring
        _ ≤ ((p + d) * p) * (p - 1) ^ d := Nat.mul_le_mul_right _ hstep
        _ = ((p + d) * (p - 1) ^ d) * p := by ring
        _ ≤ (p * p ^ d) * p := Nat.mul_le_mul_right _ ih
        _ = p * p ^ (d + 1) := by rw [pow_succ]; ring

private theorem bounded_base_exceptions (M L Q : ℕ) (hM : 0 < M) :
    ∃ N : ℕ, ∀ T : ℕ, N ≤ T → ∃ E : Finset ℕ, 2 * Q * E.card ≤ T ∧
      ∀ t ∈ range T, t ∉ E → ∀ p : ℕ, 2 ≤ p → p ≤ L →
        ∃ r : ℕ, p ≤ 2 * ((M * (t + 1) - 1) / p ^ r % p) := by
  classical
  let K := 2 * Q * (L + 1) * (M + 1)
  let d := K * L
  refine ⟨L ^ d, ?_⟩
  intro T hT
  let n := fun t : ℕ => M * (t + 1) - 1
  let I := (range (L + 1)).filter fun p => 2 ≤ p
  let bad := fun p : ℕ =>
    (range T).filter fun t => ∀ r < d, n t / p ^ r % p < p - 1
  let E := I.biUnion bad
  have count : ∀ p ∈ I, 2 * Q * (L + 1) * (bad p).card ≤ T := by
    intro p hp
    have hp₂ : 2 ≤ p := (Finset.mem_filter.mp hp).2
    have hpL : p ≤ L := by
      have h := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
      omega
    have hp₀ : 0 < p := by omega
    let P := p ^ d
    have hPT : P ≤ T := by
      calc
        P ≤ L ^ d := Nat.pow_le_pow_left hpL d
        _ ≤ T := hT
    have hcoef : K * p ≤ p + d :=
      (Nat.mul_le_mul_left K hpL).trans (by dsimp only [d]; omega)
    have hK : K * (p - 1) ^ d ≤ P := by
      apply cancel_nat hp₀
      calc
        (K * (p - 1) ^ d) * p = (K * p) * (p - 1) ^ d := by ring
        _ ≤ (p + d) * (p - 1) ^ d := Nat.mul_le_mul_right _ hcoef
        _ ≤ p * p ^ d := missing_digit_bound p hp₀ d
        _ = P * p := Nat.mul_comm _ _
    obtain ⟨C, hC, hres⟩ := missing_digit_residues p hp₀ d
    let f := fun t : ℕ => (n t / P, n t % P)
    have hinj : Set.InjOn f (↑(bad p) : Set ℕ) := by
      intro x _ y _ hxy
      have hd : n x / P = n y / P := congrArg Prod.fst hxy
      have hr : n x % P = n y % P := congrArg Prod.snd hxy
      have he : n x = n y := by
        calc
          n x = n x % P + P * (n x / P) := (Nat.mod_add_div _ _).symm
          _ = n y % P + P * (n y / P) := by rw [hd, hr]
          _ = n y := Nat.mod_add_div _ _
      have hx : 0 < M * (x + 1) := Nat.mul_pos hM (by omega)
      have hy : 0 < M * (y + 1) := Nat.mul_pos hM (by omega)
      have hm : M * (x + 1) = M * (y + 1) := by
        dsimp only [n] at he
        omega
      have hm' : (x + 1) * M = (y + 1) * M := by
        simpa only [Nat.mul_comm M] using hm
      have h₁ := cancel_nat hM hm'.le
      have h₂ := cancel_nat hM hm'.symm.le
      omega
    have hsub : (bad p).image f ⊆ (range (M * T / P + 1)).product C := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      have hxT : x + 1 ≤ T := by
        have h := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
        omega
      have hnx : n x ≤ M * T :=
        (Nat.sub_le _ _).trans (Nat.mul_le_mul_left M hxT)
      exact Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hnx)),
          hres _ (Finset.mem_filter.mp hx).2⟩
    have hcard : (bad p).card ≤ (M * T / P + 1) * (p - 1) ^ d := by
      calc
        (bad p).card = ((bad p).image f).card :=
          (Finset.card_image_of_injOn hinj).symm
        _ ≤ ((range (M * T / P + 1)).product C).card := Finset.card_le_card hsub
        _ = (M * T / P + 1) * C.card := by simp
        _ ≤ _ := Nat.mul_le_mul_left _ hC
    apply cancel_nat (c := M + 1) (by omega)
    calc
      (2 * Q * (L + 1) * (bad p).card) * (M + 1) = K * (bad p).card := by
        dsimp only [K]
        ring
      _ ≤ K * ((M * T / P + 1) * (p - 1) ^ d) := Nat.mul_le_mul_left _ hcard
      _ = (M * T / P + 1) * (K * (p - 1) ^ d) := by ring
      _ ≤ (M * T / P + 1) * P := Nat.mul_le_mul_left _ hK
      _ = (M * T / P) * P + P := by ring
      _ ≤ M * T + T := Nat.add_le_add (Nat.div_mul_le_self _ _) hPT
      _ = T * (M + 1) := by ring
  have hI : I.card ≤ L + 1 := by
    have hs : I ⊆ range (L + 1) := fun _ hp => (Finset.mem_filter.mp hp).1
    simpa using Finset.card_le_card hs
  have hsum : E.card ≤ ∑ p ∈ I, (bad p).card := by
    dsimp only [E]
    exact Finset.card_biUnion_le
  refine ⟨E, ?_, ?_⟩
  · apply cancel_nat (c := L + 1) (by omega)
    calc
      (2 * Q * E.card) * (L + 1) = (2 * Q * (L + 1)) * E.card := by ring
      _ ≤ (2 * Q * (L + 1)) * (∑ p ∈ I, (bad p).card) :=
        Nat.mul_le_mul_left _ hsum
      _ = ∑ p ∈ I, 2 * Q * (L + 1) * (bad p).card := by rw [Finset.mul_sum]
      _ ≤ ∑ _p ∈ I, T := Finset.sum_le_sum count
      _ = I.card * T := by simp
      _ ≤ (L + 1) * T := Nat.mul_le_mul_right _ hI
      _ = T * (L + 1) := Nat.mul_comm _ _
  · intro t ht hte p hp₂ hpL
    by_contra! h
    have hpI : p ∈ I :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp₂⟩
    have htbad : t ∈ bad p := by
      refine Finset.mem_filter.mpr ⟨ht, ?_⟩
      intro r _
      have hr : 2 * (n t / p ^ r % p) < p := h r
      omega
    exact hte (Finset.mem_biUnion.mpr ⟨p, hpI, htbad⟩)

def H1 : Prop :=
  ∀ k : ℕ, ∃ A : ℕ, ∀ M : ℕ, k + 1 < M → ∀ N : ℕ,
    ∃ T : ℕ, N ≤ T ∧ ∃ S : Finset ℕ, S ⊆ range T ∧ T ≤ A * S.card ∧
      ∀ t ∈ S, let n := M * (t + 1) - 1
        ∀ p : ℕ, p.Prime → n % p ≤ k → p * ((p + 1) / 2) ≤ n

def H2 : Prop :=
  ∀ k : ℕ, ∃ D : ℕ, ∀ M : ℕ, k + 1 < M →
    ∃ L N : ℕ, ∀ T : ℕ, N ≤ T → ∀ S : Finset ℕ,
      (∀ t : ℕ, t ∈ S ↔ t < T ∧
        (let n := M * (t + 1) - 1
         ∀ p : ℕ, p.Prime → n % p ≤ k → p * ((p + 1) / 2) ≤ n)) →
      ∃ U : Finset ℕ, U ⊆ S ∧ S.card ≤ D * U.card ∧
        ∀ t ∈ U, let n := M * (t + 1) - 1
          ∀ p : ℕ, p.Prime → L < p → p * p ≤ n → n % p ≤ k →
            2 * (n / p % p) < p →
            ∃ r : ℕ, p ≤ 2 * (n / p ^ (r + 2) % p)

theorem main : H1 → H2 →
    OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R1_H2_R2.H2 := by
  classical
  intro h1 h2 k
  obtain ⟨A, hA⟩ := h1 k
  obtain ⟨D, hD⟩ := h2 k
  let Q := A * D
  let C := 8 * Q * (k + 1)
  let B := max (2 * k + 2) C
  refine ⟨B, le_max_left _ _, ?_⟩
  intro M hMk _
  obtain ⟨L, N, htail⟩ := hD M hMk
  obtain ⟨N', hfinite⟩ := bounded_base_exceptions M L Q (by omega)
  obtain ⟨T, hT, S₀, hS₀, hS₀card, hS₀size⟩ :=
    hA M hMk (N + N' + (2 * C) * (2 * C) * M + 2 * C + 1)
  let S := (range T).filter fun t =>
    let n := M * (t + 1) - 1
    ∀ p : ℕ, p.Prime → n % p ≤ k → p * ((p + 1) / 2) ≤ n
  obtain ⟨U, hUS, hSU, hUg⟩ := htail T (by omega) S (by
    intro t
    simp only [S, Finset.mem_filter, Finset.mem_range])
  obtain ⟨E, hE, hEg⟩ := hfinite T (by omega)
  have hsub : S₀ ⊆ S := fun t ht =>
    Finset.mem_filter.mpr ⟨hS₀ ht, hS₀size t ht⟩
  have hTU : T ≤ Q * U.card := by
    calc
      T ≤ A * S₀.card := hS₀card
      _ ≤ A * S.card := Nat.mul_le_mul_left _ (Finset.card_le_card hsub)
      _ ≤ A * (D * U.card) := Nat.mul_le_mul_left _ hSU
      _ = Q * U.card := by dsimp only [Q]; ring
  let G := U \ E
  have hG : G ⊆ range T := fun _ ht =>
    (Finset.mem_filter.mp (hUS (Finset.mem_sdiff.mp ht).1)).1
  have hcover : U ⊆ G ∪ E := by
    intro t ht
    by_cases he : t ∈ E
    · exact Finset.mem_union.mpr (Or.inr he)
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨ht, he⟩))
  have hunion : (G ∪ E).card ≤ G.card + E.card := Finset.card_union_le G E
  have hsplit := (Finset.card_le_card hcover).trans hunion
  have hremain : T ≤ 2 * Q * G.card := by
    have hd : 2 * T ≤ (2 * Q) * U.card := by
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 2 hTU
    have hle := Nat.mul_le_mul_left (2 * Q) hsplit
    rw [Nat.mul_add] at hle
    omega
  let s := Nat.sqrt (M * T)
  let R := (k + 1) * (T / B + s + 1)
  have hs : s * s ≤ M * T := Nat.sqrt_le _
  have hsq : (2 * C * s) * (2 * C * s) ≤ T * T := by
    calc
      _ = ((2 * C) * (2 * C)) * (s * s) := by ring
      _ ≤ ((2 * C) * (2 * C)) * (M * T) := Nat.mul_le_mul_left _ hs
      _ = ((2 * C) * (2 * C) * M) * T := by ring
      _ ≤ T * T := Nat.mul_le_mul_right _ (by omega)
  have hsT : 2 * C * s ≤ T := by
    by_contra! h
    have hle := Nat.mul_le_mul_left T (Nat.le_of_lt h)
    have hlt := Nat.mul_lt_mul_of_pos_right h (show 0 < 2 * C * s by omega)
    omega
  have hroot : C * (s + 1) ≤ T := by
    have h : 2 * (C * (s + 1)) ≤ T + T := by
      calc
        _ = 2 * C * s + 2 * C := by ring
        _ ≤ T + T := Nat.add_le_add hsT (by omega)
    omega
  have hquot : C * (T / B) ≤ T := by
    calc
      _ ≤ B * (T / B) := Nat.mul_le_mul_right _ (le_max_right _ _)
      _ = (T / B) * B := Nat.mul_comm _ _
      _ ≤ T := Nat.div_mul_le_self _ _
  have hR : (4 * Q) * R ≤ T := by
    have heq : 2 * ((4 * Q) * R) = C * (T / B) + C * (s + 1) := by
      dsimp only [C, R]
      ring
    omega
  have hstrict : R < G.card := by
    by_contra! h
    have hle := Nat.mul_le_mul_left (2 * Q) h
    have heq : (2 * Q) * R + (2 * Q) * R = (4 * Q) * R := by ring
    omega
  refine ⟨T, G, hG, hstrict, ?_⟩
  intro t ht p hp _ i hi heq
  have htU : t ∈ U := (Finset.mem_sdiff.mp ht).1
  by_cases hpL : p ≤ L
  · exact hEg t (hG ht) (Finset.mem_sdiff.mp ht).2 p hp.two_le hpL
  · let n := M * (t + 1) - 1
    have hlow : n % p ≤ k := heq.trans_le hi
    by_cases hfirst : p ≤ 2 * (n / p % p)
    · exact ⟨1, by simpa only [pow_one] using hfirst⟩
    · have hmin : p * ((p + 1) / 2) ≤ n :=
        (Finset.mem_filter.mp (hUS htU)).2 p hp hlow
      have hlarge : p * p ≤ n := by
        by_contra! hsmall
        have hq : (p + 1) / 2 ≤ n / p :=
          (Nat.le_div_iff_mul_le hp.pos).2 (by simpa [Nat.mul_comm] using hmin)
        have hqp : n / p < p := (Nat.div_lt_iff_lt_mul hp.pos).2 hsmall
        rw [Nat.mod_eq_of_lt hqp] at hfirst
        omega
      obtain ⟨r, hr⟩ :=
        hUg t htU p hp (lt_of_not_ge hpL) hlarge hlow (lt_of_not_ge hfirst)
      exact ⟨r + 2, hr⟩

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R1_H2_R2_H2_R1
